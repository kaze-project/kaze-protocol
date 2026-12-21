import Kimi.Spec.Input
import Glimmer.Proof.Input

namespace Kimi
open Kaze
open Glimmer (Utf8)

@[simp] theorem Entry.bytes_ofBytes (b : ByteArray) : (ofBytes b).bytes = b := by
  unfold ofBytes String.fromUTF8?
  by_cases h : b.IsValidUTF8 <;> simp [h, bytes]

namespace Spec

private theorem mapped (p : List UInt8) (bs : List UInt8) :
    Rule.trace utf8 p (bs.map Octet.byte) =
      Prod.map id (List.map Decode.lift)
        (Rule.trace Glimmer.Spec.utf8 p (bs.map Glimmer.Octet.byte)) := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, Rule.trace, utf8, Glimmer.Spec.utf8, ih,
      Prod.map, List.map_append, id_eq]

/-- Any subdivision of a well-formed UTF-8 span works, down to individual
bytes and including the ordinary spellings of every structural marker. -/
theorem decode_string (s : String) :
    Rule.trace utf8 [] (bytes s) = ([], letters s) := by
  rw [bytes, mapped, Glimmer.Spec.decode_string]
  simp [Prod.map, letters, List.map_map, Function.comp_def, Decode.lift]

end Spec

namespace Decode
variable {A : Type}

/-- What a consumer must respect for the whole-token fast path. -/
def Joins (k : Sink A Part) : Prop :=
  ∀ a s t, s ≠ "" → t ≠ "" →
    k (k a (.text s)) (.text t) = k a (.text (s ++ t))

theorem refines : Kaze.Rule.Refines step Spec.utf8 Utf8.pending := by
  intro u o
  cases o with
  | ctrl c => cases u <;> cases c <;> rfl
  | byte b =>
    have h := Glimmer.Utf8.refines u (.byte b)
    simp only [Glimmer.Utf8.step, Glimmer.Spec.utf8, Prod.map, id_eq] at h
    simp only [step, Spec.utf8, ← h, Prod.map, id_eq]

theorem fold_letters (k : Sink A Part) (h : Joins k) (a : A) (s : String) (hs : s ≠ "") :
    (Spec.letters s).foldl k a = k a (.text s) := by
  suffices ∀ cs : List Char, cs ≠ [] → ∀ a,
      (cs.map fun c => Part.text (String.singleton c)).foldl k a =
      k a (.text (String.ofList cs)) by
    simpa [Spec.letters] using this s.toList (by simpa using hs) a
  intro cs
  induction cs with
  | nil => simp
  | cons c cs ih =>
    intro _ a
    rw [List.map_cons, List.foldl_cons, String.ofList_cons]
    by_cases e : cs = []
    · simp [e]
    rw [ih e, h _ _ _ (by simp) (by simpa using e)]

theorem trace_string (s : String) :
    Rule.trace step .ready (Spec.bytes s) = (.ready, Spec.letters s) := by
  have e := refines.trace_eq .ready (Spec.bytes s)
  rw [show Utf8.pending .ready = [] by rfl, Spec.decode_string] at e
  generalize Rule.trace step .ready (Spec.bytes s) = p at *
  obtain ⟨q, t⟩ := p
  cases q <;> simp_all [Prod.map, Utf8.pending]

theorem feedEntry_eq (k : Sink A Part) (h : Joins k) (p : Utf8 × A) (e : Entry) :
    feedEntry k p e = (e.bytes.data.toList.map Octet.byte).foldl (push k) p := by
  unfold feedEntry
  split
  · next s u =>
    obtain ⟨r, a⟩ := p
    change r = _ at u
    subst r
    change _ = (Spec.bytes s).foldl (Kaze.Rule.push step k) (.ready, a)
    rw [Kaze.Rule.push_eq, trace_string]
    split
    · next he => simp [Spec.letters, String.isEmpty_iff.mp he]
    · next he => simp [fold_letters k h a s (by simpa using he)]
  · rw [List.foldl_map, Array.foldl_toList]

theorem feedId_eq (v : Vocab) (k : Sink A Part) (h : Joins k) (p : Utf8 × A) (x : TokenId) :
    feedId v k p x = (Spec.piece v x).foldl (push k) p := by
  cases e : v.entry? x <;> simp [feedId, Spec.piece, e, feedEntry_eq k h]

theorem feed_eq (v : Vocab) (k : Sink A Part) (h : Joins k) (p : Utf8 × A)
    (xs : Array TokenId) :
    xs.foldl (feedId v k) p = (Spec.expand v xs.toList).foldl (push k) p := by
  rw [← Array.foldl_toList, Spec.expand, List.foldl_flatMap]
  exact congrArg (fun f => xs.toList.foldl f p)
    (funext fun q => funext fun x => feedId_eq v k h q x)

end Decode
end Kimi
