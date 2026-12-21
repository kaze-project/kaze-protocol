import Glm53.Parser
import Glm53.Proof.Viable
import Glimmer.Proof.Forced
import Glm53.Proof.Input
import Glm53.Proof.Batch

/-! The fast path consumes complete UTF-8 pieces directly. The spec
knows only ordinary octets and individual Unicode scalars. -/
namespace Glm53.Parser
open Kaze
variable {A : Type}

private theorem run_text (ts : Tools) (k : Sink A Event) (h : Compatible k) (m : Machine) (r : Run)
    (a : A) (s : String) (ne : s ≠ "")
    (single : ∀ x, Machine.step ts m (.char x) = (m,[r.event (String.singleton x)])) :
    (s.toList.map Glyph.char).foldl (Rule.push (Machine.step ts) k) (m, a) =
      (m, k a (r.event s)) := by
  suffices ∀ xs : List Char, xs ≠ [] →
      (xs.map Glyph.char).foldl (Rule.push (Machine.step ts) k) (m,a) =
      (m, k a (r.event (String.ofList xs))) by
    simpa using this s.toList (by simpa)
  intro xs
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    intro _
    rw [List.map_cons, List.foldl_cons]
    have e : Rule.push (Machine.step ts) k (m,a) (.char x) =
        (m, k a (r.event (String.singleton x))) := by simp [Rule.push,single]
    rw [e, String.ofList_cons]
    by_cases nil : xs = []
    · simp [nil]
    · rw [ih _ nil, h]

private theorem silent (ts : Tools) (k : Sink A Event) (m : Machine) (a : A) (xs : List Char)
    (single : ∀ x, Machine.step ts m (.char x) = (m,[])) :
    (xs.map Glyph.char).foldl (Rule.push (Machine.step ts) k) (m,a) = (m,a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [List.map_cons, List.foldl_cons, Rule.push, single,
      List.foldl_nil] using ih

private theorem key_text (ts : Tools) (k : Sink A Event) (n : Nat) (c : Context)
    (key : String) (a : A) (xs : List Char) :
    (xs.map Glyph.char).foldl (Rule.push (Machine.step ts) k) (⟨n,.key c key,none⟩,a) =
      (⟨n,.key c (key ++ String.ofList xs),none⟩,a) := by
  induction xs generalizing key with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.foldl_cons, String.ofList_cons, ← String.append_assoc,
      String.append_singleton]
    exact ih _

open Glimmer.JsonText

private theorem json_text (ts : Tools) (k : Sink A Event) (h : Compatible k)
    (n : Nat) (c : Context) (key : String) (prop : Property) (q : Cursor) (a : A)
    (xs : List Char) (ne : xs ≠ []) (ok : JsonPrefix.viable (q.run (String.ofList xs)) = true) :
    (xs.map Glyph.char).foldl (Rule.push (Machine.step ts) k)
        (⟨n,.value c (.json key prop q),none⟩, a) =
      (⟨n,.value c (.json key prop (q.run (String.ofList xs))),none⟩,
        k a (.data n .json (String.ofList xs))) := by
  induction xs generalizing q a with
  | nil => contradiction
  | cons x xs ih =>
    rw [String.ofList_cons, Cursor.run_append] at ok
    have head : JsonPrefix.viable (q.run (String.singleton x)) = true := by
      cases e : JsonPrefix.viable (q.run (String.singleton x)) with
      | true => rfl
      | false => rw [JsonPrefix.rejected_run _ e] at ok; contradiction
    simp only [List.map_cons, List.foldl_cons, Rule.push, Machine.step, Machine.char, Machine.data,
      head, ↓reduceIte, Machine.advance, List.foldl_nil, String.ofList_cons, Cursor.run_append]
    by_cases nil : xs = []
    · simp [nil]
    · rw [ih _ _ nil ok]
      exact congrArg (Prod.mk _) (h a (.data n .json) _ _)

private theorem preview_text (ts : Tools) (k : Sink A Event) (h : Compatible k)
    (n : Nat) (c : Context) (key : String) (prop : Property) (raw : String) (q : Cursor) (a : A)
    (xs : List Char) (ne : xs ≠ []) (ok : (q.run (String.ofList xs)).forced prop.alternatives = false) :
    (xs.map Glyph.char).foldl (Rule.push (Machine.step ts) k)
        (⟨n,.value c (.infer key prop raw q),none⟩, a) =
      (⟨n,.value c (.infer key prop (raw ++ String.ofList xs) (q.run (String.ofList xs))),none⟩,
        k a (.data n .preview (String.ofList xs))) := by
  induction xs generalizing q a raw with
  | nil => contradiction
  | cons x xs ih =>
    rw [String.ofList_cons, Cursor.run_append] at ok
    have head : (q.run (String.singleton x)).forced prop.alternatives = false := by
      cases e : (q.run (String.singleton x)).forced prop.alternatives with
      | false => rfl
      | true => rw [Cursor.forced_run _ _ e] at ok; contradiction
    simp only [List.map_cons, List.foldl_cons, Rule.push, Machine.step, Machine.char, Machine.data,
      head, Bool.false_eq_true, ↓reduceIte, Machine.advance, List.foldl_nil, String.ofList_cons,
      Cursor.run_append]
    by_cases nil : xs = []
    · simp [nil]
    · rw [ih _ _ _ nil ok, String.append_assoc]
      exact congrArg (Prod.mk _) (h a (.data n .preview) _ _)

theorem text_eq (ts : Tools) (k : Sink A Event) (h : Compatible k) (p : Machine × A)
    (s : String) :
    text ts k p s = (s.toList.map Glyph.char).foldl (Rule.push (Machine.step ts) k) p := by
  rw [text.eq_def]
  split
  · next e => rw [String.isEmpty_iff.mp e]; rfl
  · next hempty =>
    have ne : s ≠ "" := mt String.isEmpty_iff.mpr hempty
    obtain ⟨⟨n,m,stop⟩,a⟩ := p
    cases stop with
    | some t =>
      rw [silent ts k ⟨n,m,some t⟩ a s.toList (fun _ => rfl)]
      cases m <;> try rfl
      case value c f => cases f <;> rfl
    | none =>
      cases m with
      | body ch => exact (run_text ts k h _ (.text ch) a s ne (fun _ => rfl)).symm
      | key c key => simpa using (key_text ts k n c key a s.toList).symm
      | value c f =>
        cases f with
        | skip => exact (silent ts k _ a s.toList (fun _ => rfl)).symm
        | escaped key => exact (run_text ts k h _ (.data n .escaped) a s ne (fun _ => rfl)).symm
        | json key prop q =>
          cases ok : JsonPrefix.viable (q.run s) with
          | false => simp [ok, scalars, String.foldl_eq_foldl_toList,List.foldl_map]
          | true =>
            simp only [ok, ↓reduceIte]
            simpa using (json_text ts k h n c key prop q a s.toList (by simpa) (by simpa)).symm
        | infer key prop raw q =>
          cases ok : (q.run s).forced prop.alternatives with
          | true => simp [ok, scalars, String.foldl_eq_foldl_toList,List.foldl_map]
          | false =>
            simp only [ok, Bool.false_eq_true, ↓reduceIte]
            simpa using (preview_text ts k h n c key prop raw q a s.toList (by simpa) (by simpa)).symm
      | _ => simp [scalars,String.foldl_eq_foldl_toList,List.foldl_map]

private theorem fromUTF8 {b : ByteArray} {s : String} (e : String.fromUTF8? b = some s) :
    b = s.toByteArray := by
  unfold String.fromUTF8? at e
  split at e
  · cases e; rfl
  · contradiction

theorem decode_bytes (s : String) :
    Rule.trace decode .ready (Spec.bytes s) = (.ready,s.toList.map Glyph.char) := by
  have h := decode_refines.trace_eq .ready (Spec.bytes s)
  change Prod.map _ _ _ = Rule.trace Spec.unicode [] (Spec.bytes s) at h
  rw [Spec.decode_string] at h
  generalize Rule.trace decode .ready (Spec.bytes s) = p at *
  obtain ⟨u,gs⟩ := p
  cases u <;> simp [Glimmer.Utf8.pending] at h
  rw [h]

theorem bytes_eq (ts : Tools) (k : Sink A Event) (h : Compatible k) (p : Pipeline A)
    (b : ByteArray) :
    bytes ts k p b = (b.data.toList.map Octet.byte).foldl (pipeline ts k) p := by
  obtain ⟨u,m,a⟩ := p
  have slow (p : Pipeline A) :
      b.data.foldl (fun q x => pipeline ts k q (.byte x)) p =
        (b.data.toList.map Octet.byte).foldl (pipeline ts k) p := by
    rw [List.foldl_map, Array.foldl_toList]
  cases u with
  | ready =>
    cases e : String.fromUTF8? b with
    | none => simpa only [bytes,e] using slow (.ready,m,a)
    | some s =>
      rw [bytes]
      simp only [e, text_eq ts k h]
      rw [fromUTF8 e]
      change _ = (Spec.bytes s).foldl (Rule.push decode _) _
      rw [Rule.push_eq decode, decode_bytes]
  | _ => exact slow _

theorem token_eq (v : Vocab) (ts : Tools) (k : Sink A Event) (h : Compatible k)
    (p : Pipeline A) (i : TokenId) :
    token v ts k p i = (Spec.piece v i).foldl (pipeline ts k) p := by
  by_cases lo : i < 154820
  · by_cases ok : v.offset i < v.offset (i+1) ∧ v.offset (i+1) ≤ v.bytes.size
    · simp [token, Vocab.count, Spec.piece, lo, ok.1, ok.2, bytes_eq ts k h]
    · simp only [token, Vocab.count, Spec.piece, lo, ok, ↓reduceIte]
      rfl
  · simp [token, Vocab.count, Spec.piece, lo]

theorem feed_eq (p : Parser) (k : Sink A Event) (h : Compatible k)
    (a : A) (ids : Array TokenId) :
    p.feedWith k a ids =
      p.unpack ((Spec.expand p.vocab ids.toList).foldl (pipeline p.tools k) (p.pack a)) := by
  simp only [feedWith, ← Array.foldl_toList, Spec.expand, List.foldl_flatMap]
  rw [show token p.vocab p.tools k = _ from
    funext fun q => funext fun i => token_eq p.vocab p.tools k h q i]

end Glm53.Parser
