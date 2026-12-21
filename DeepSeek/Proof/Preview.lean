import DeepSeek.Proof.Provenance

/-!
A preview denotes the *first* parameter of its key. If its invocation
continues, the preview grows or becomes the prefix of the final raw field,
even across duplicates, unknown tools, malformed JSON or interrupted tags.
-/
namespace DeepSeek
namespace Spec
open Kaze

def Invocation.firstValue (inv : Invocation) (key : String) : Option Parameter :=
  inv.parameters.find? (fun p => p.key == key)

theorem Invocation.first_absent (inv : Invocation) (ts : Tools) (key : String) :
    inv.firstValue key = none ↔ key ∉ (inv.summary ts).keys := by
  have keys (s : Summary) (ps : List Parameter) :
      key ∈ (ps.foldl (Summary.add (inv.root ts)) s).keys ↔
      key ∈ s.keys ∨ ∃ p ∈ ps, p.key = key := by
    induction ps generalizing s with
    | nil => simp
    | cons p ps ih =>
      rw [List.foldl_cons, ih, Summary.add_keys]
      simp only [List.contains_iff_mem, List.mem_cons, or_and_right, exists_or, exists_eq_left]
      split
      · next h =>
        by_cases e : p.key = key
        · subst key; simp [h]
        · simp [e]
      · simp [eq_comm,or_assoc]
  rw [summary, keys]
  simp [firstValue, List.find?_eq_none, Summary.initial, Summary.keys]

private theorem Invocation.first_keep (inv : Invocation) (k : String) (x p : Parameter)
    (h : inv.firstValue k = some x) : (inv.add p).firstValue k = some x := by
  simp [firstValue, add, List.find?_append, show inv.parameters.find? _ = some x from h]

private theorem Invocation.first_new (inv : Invocation) (k : String) (p : Parameter)
    (h : inv.firstValue k = none) (eq : p.key = k) : (inv.add p).firstValue k = some p := by
  simp [firstValue, add, List.find?_append, show inv.parameters.find? _ = none from h, eq]

inductive Tracks (i : Nat) (p : Preview) : Document → Prop where
  | archived {r t xs cur n inv raw}
      (atIndex : xs[i]? = some inv)
      (found : Invocation.firstValue inv p.key = some ⟨p.key,p.flag,raw⟩)
      (pre : p.raw.toList <+: raw.toList) : Tracks i p ⟨r,t,xs,cur,n⟩
  | waiting {r t xs n inv raw} (eq : i = xs.length)
      (found : Invocation.firstValue inv p.key = some ⟨p.key,p.flag,raw⟩)
      (pre : p.raw.toList <+: raw.toList) : Tracks i p ⟨r,t,xs,.call inv,n⟩
  | other {r t xs n inv q raw} (eq : i = xs.length)
      (found : Invocation.firstValue inv p.key = some ⟨p.key,p.flag,raw⟩)
      (pre : p.raw.toList <+: raw.toList) : Tracks i p ⟨r,t,xs,.value inv q,n⟩
  | active {r t xs n inv raw} (eq : i = xs.length)
      (absent : Invocation.firstValue inv p.key = none)
      (pre : p.raw.toList <+: raw.toList) : Tracks i p ⟨r,t,xs,.value inv ⟨p.key,p.flag,raw⟩,n⟩


namespace Tracks
variable {i : Nat} {p : Preview} {d : Document}

theorem next (h : Tracks i p d) (ts : Tools) (x : Item) :
    Tracks i p (emit ts d x).1 := by
  cases h with
  | @archived r t xs cur n inv raw atI found pre =>
    cases cur <;> cases x
    all_goals try (rename_i ch _; guard_hyp ch : Channel; cases ch)
    all_goals simp only [emit]
    all_goals first | exact archived atI found pre | exact archived (by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atI).choose, atI]) found pre
  | waiting eq found pre =>
    cases x with
    | text ch => cases ch <;> exact waiting eq found pre
    | parameter => exact other eq found pre
    | endInvoke => exact archived (by rw [eq, List.getElem?_concat_length]) found pre
    | _ => exact waiting eq found pre
  | other eq found pre =>
    cases x with
    | text ch => cases ch <;> exact other eq found pre
    | endParameter => exact waiting eq (Invocation.first_keep _ _ _ _ found) pre
    | _ => exact other eq found pre
  | active eq absent pre =>
    cases x with
    | text ch => cases ch <;> exact active eq absent pre
    | endParameter => exact waiting eq (Invocation.first_new _ _ _ absent rfl) pre
    | data =>
      apply active eq absent
      rw [String.toList_append]
      exact pre.trans (List.prefix_append ..)
    | _ => exact active eq absent pre

theorem word (h : Tracks i p d) (ts : Tools) (xs : List Item) :
    Tracks i p (Rule.trace (emit ts) d xs).1 := by
  induction xs generalizing d with
  | nil => exact h
  | cons x xs ih => exact ih (h.next ts x)

theorem of_preview {c : Call} (ts : Tools) (hc : (d.view ts).calls[i]? = some c)
    (hp : c.preview = some p) : Tracks i p d := by
  obtain ⟨eq,inv,cur,h,_⟩ := (d.preview_exact ts _ _ p).mp ⟨hc,hp⟩
  obtain ⟨r,t,xs,cur',n⟩ := d
  simp only at cur
  subst cur'
  exact active eq ((inv.first_absent ts _).mpr h) List.prefix_rfl

theorem same (h : Tracks i p d) (ts : Tools) {c : Call} {q : Preview}
    (hc : (d.view ts).calls[i]? = some c) (hq : c.preview = some q) (key : p.key = q.key) :
    p.flag = q.flag ∧ p.raw.toList <+: q.raw.toList := by
  obtain ⟨eq,inv,cur,absent,_⟩ := (d.preview_exact ts _ _ q).mp ⟨hc,hq⟩
  have missing := (inv.first_absent ts q.key).mpr absent
  rw [← key] at missing
  cases h with
  | archived atI =>
    simp only [Document.index] at eq
    rw [eq] at atI
    simp at atI
  | waiting => contradiction
  | other _ found =>
    cases cur
    rw [missing] at found
    contradiction
  | active _ _ pre =>
    simp only [Current.value.injEq, Parameter.mk.injEq] at cur
    exact ⟨cur.2.2.1,cur.2.2.2 ▸ pre⟩

theorem closed (h : Tracks i p d) {inv : Invocation} (hc : d.archive[i]? = some inv) :
    ∃ raw, inv.firstValue p.key = some ⟨p.key,p.flag,raw⟩ ∧ p.raw.toList <+: raw.toList := by
  cases h with
  | archived atI found pre =>
    simp only at hc
    rw [atI] at hc
    cases hc
    exact ⟨_,found,pre⟩
  | waiting eq | other eq | active eq => simp [eq] at hc

end Tracks

theorem document_suffix (v : Vocab) (ts : Tools) (m : Mode)
    {xs ys : List TokenId} (pre : xs <+: ys) (e : Option End) :
    ∃ more, (run v ts m ys e).document =
      (Rule.trace (emit ts) (run v ts m xs none).document more).1 := by
  obtain ⟨zs,rfl⟩ := pre
  simp only [run, expand, terminate, List.flatMap_append, List.append_nil, List.append_assoc]
  suffices ∀ w z, ∃ more, (derive ts m (w ++ z)).document =
      (Rule.trace (emit ts) (derive ts m w).document more).1 from this _ _
  intro w z
  simp only [derive, Rule.trace_append]
  exact ⟨_,rfl⟩

end Spec

namespace Parser
variable (v : Vocab) (ts : Tools) (m : Mode)
  (xs ys : List (Array TokenId)) (pre : flatten xs <+: flatten ys) (e : Option End)

include pre

theorem preview_tracks {i : Nat} {a : Call} {p : Preview}
    (old : ((new v ts m).collected xs none).output.calls[i]? = some a) (hp : a.preview = some p) :
    Spec.Tracks i p (Spec.run v ts m (flatten ys) e).document := by
  rw [collected_correct] at old
  obtain ⟨more,ext⟩ := Spec.document_suffix v ts m pre e
  rw [ext]
  exact (Spec.Tracks.of_preview ts old hp).word ts more

/-- Even if a key occurs again on the wire, the same visible preview
can only grow. A change of key denotes a different field. -/
theorem preview_irrevocable {i : Nat} {a b : Call} {p q : Preview}
    (old : ((new v ts m).collected xs none).output.calls[i]? = some a) (hp : a.preview = some p)
    (latest : ((new v ts m).collected ys e).output.calls[i]? = some b) (hq : b.preview = some q)
    (key : p.key = q.key) :
    p.flag = q.flag ∧ p.raw.toList <+: q.raw.toList := by
  rw [collected_correct] at latest
  exact (preview_tracks v ts m xs ys pre e old hp).same ts latest hq key

/-- All raw data exposed in a preview belongs to the first occurrence
of the key in the eventual closed invocation. -/
theorem preview_closed {i : Nat} {a b : Call} {p : Preview}
    (old : ((new v ts m).collected xs none).output.calls[i]? = some a) (hp : a.preview = some p)
    (latest : ((new v ts m).collected ys e).output.calls[i]? = some b) (done : b.closed = true) :
    ∃ inv raw, (Spec.run v ts m (flatten ys) e).document.archive[i]? = some inv ∧
      b = Spec.Invocation.snapshot ts i inv ∧
      inv.firstValue p.key = some ⟨p.key,p.flag,raw⟩ ∧ p.raw.toList <+: raw.toList := by
  rw [collected_correct] at latest
  let d := (Spec.run v ts m (flatten ys) e).document
  obtain ⟨inv,hi,eq⟩ := (d.closed_iff ts i b).mp ⟨latest,done⟩
  obtain ⟨raw,h⟩ := (preview_tracks v ts m xs ys pre e old hp).closed hi
  exact ⟨inv,raw,hi,eq,h⟩

end Parser
end DeepSeek
