import Glm53.Proof.Streaming
import Glm53.Proof.Object

namespace Glm53.Spec.Document

/-- Complete calls by original ordinal, plus the sole possible partial
call. Look up a record without any event processing. -/
def slot (d : Document) (ts : Tools) (i : Nat) : Option Call :=
  if i = d.history.calls.length then d.current ts
  else d.history.calls[i]?.map (fun c => c.closed ts i)

theorem lookup (d : Document) (ts : Tools) (i : Nat) :
    (d.output ts).calls[i]? = d.slot ts i := by
  cases h : d.current ts with
  | some c =>
    simp only [output,h,slot,Array.getElem?_push]
    simp [History.output,List.getElem?_mapIdx]
  | none =>
    by_cases eq : i = d.history.calls.length
    · subst i; simp [output, h, slot, History.output]
    · simp [output, h, slot, History.output, List.getElem?_mapIdx, eq]

theorem counts (d : Document) (ts : Tools) (n : Nat) :
    let s := d.status n
    (d.output ts).calls.size = s.closed + s.current.isSome.toNat ∧
      (s.current = none ∨ s.current = some s.closed) := by
  obtain ⟨h,m,e⟩ := d
  cases m <;>
    simp [status, Mode.status, Mode.current, output, current, History.output]

theorem active (d : Document) (ts : Tools) {c : Call} (hc : d.current ts = some c) :
    c.index = d.history.calls.length ∧ c.complete = false := by
  obtain ⟨h,m,e⟩ := d
  cases m <;> simp [current] at hc <;> subst c
  all_goals first | exact ⟨rfl,rfl⟩ |
    (simp only [Invocation.live, Summary.partialValue]; split <;> exact ⟨rfl,rfl⟩)

theorem index (d : Document) (ts : Tools) {i : Nat} {c : Call}
    (h : (d.output ts).calls[i]? = some c) :
    c.index = i ∧ (c.complete = true ↔ i < d.history.calls.length) := by
  rw [lookup, slot] at h
  split at h
  · next eq =>
    have hc := d.active ts h
    simp [hc.1,hc.2,eq]
  · obtain ⟨a,pos,rfl⟩ := Option.map_eq_some_iff.mp h
    have lt := (List.getElem?_eq_some_iff.mp pos).choose
    exact ⟨rfl, iff_of_true rfl lt⟩

theorem complete (d : Document) (ts : Tools) {i : Nat} {c : Call}
    (h : (d.output ts).calls[i]? = some c) (done : c.complete = true) :
    ∃ a, d.history.calls[i]? = some a ∧ c = a.closed ts i := by
  have ne := Nat.ne_of_lt ((d.index ts h).2.mp done)
  rw [lookup, slot, ite_eq_right ne] at h
  obtain ⟨a,pos,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨a,pos,rfl⟩

theorem confirmed (d : Document) (ts : Tools) (i : Nat) (a : Invocation)
    (h : d.history.calls[i]? = some a) :
    (d.output ts).calls[i]? = some (a.closed ts i) := by
  have ne := Nat.ne_of_lt (List.getElem?_eq_some_iff.mp h).choose
  rw [lookup, slot, ite_eq_right ne, h]
  rfl

theorem preview (d : Document) (ts : Tools) {i : Nat} {c : Call}
    (h : (d.output ts).calls[i]? = some c) {p : Preview} (hp : c.preview = some p) :
    c.complete = false ∧ ∃ a, d.stage = .value a ⟨p.key,p.raw⟩ ∧
      p.key ∉ (a.summary ts).keys ∧ c = a.live ts i ⟨p.key,p.raw⟩ := by
  rw [lookup, slot] at h
  split at h
  · next eq =>
    refine ⟨(d.active ts h).2,?_⟩
    obtain ⟨history,m,e⟩ := d
    cases m <;> simp [current] at h <;> subst c
    all_goals try contradiction
    case value a f =>
      by_cases old : f.key ∈ (a.summary ts).keys
      · simp [Invocation.live, Summary.partialValue, Summary.call, old] at hp
      · simp [Invocation.live, Summary.partialValue, old] at hp
        subst p
        exact ⟨a,rfl,old,by rw [eq]⟩
  · obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp h
    contradiction

end Glm53.Spec.Document

namespace Glm53.Parser

theorem snapshot_exact (v : Vocab) (ts : Tools) (xs : List (Array TokenId)) (e : Option End)
    (i : Nat) :
    ((new v ts).collected xs e).output.calls[i]? =
      (Spec.run v ts (flatten xs) e).document.slot ts i := by
  rw [collected_correct]
  exact Spec.Document.lookup ..

/-- No missing slots, no speculative closures, and consecutive indices. -/
theorem counts_exact (v : Vocab) (ts : Tools) (xs : List (Array TokenId)) (e : Option End) :
    let r := (new v ts).collected xs e
    r.output.calls.size = r.status.closed + r.status.current.isSome.toNat ∧
    (r.status.current = none ∨ r.status.current = some r.status.closed) ∧
    ∀ i c, r.output.calls[i]? = some c →
      c.index = i ∧ (c.complete = true ↔ i < r.status.closed) := by
  rw [collected_correct]
  let d := Spec.run v ts (flatten xs) e
  have q := d.document.counts ts d.pending.length
  exact ⟨q.1,q.2,fun _ _ h => d.document.index ts h⟩

theorem preview_sound (v : Vocab) (ts : Tools) (xs : List (Array TokenId)) (e : Option End)
    {i : Nat} {c : Call} (h : ((new v ts).collected xs e).output.calls[i]? = some c)
    {p : Preview} (hp : c.preview = some p) :
    c.complete = false ∧ ∃ a,
      (Spec.run v ts (flatten xs) e).document.stage = .value a ⟨p.key,p.raw⟩ ∧
      p.key ∉ (a.summary ts).keys ∧ c = a.live ts i ⟨p.key,p.raw⟩ := by
  rw [collected_correct] at h
  exact Spec.Document.preview _ _ h hp

/-- A completed slot has *the exact name and argument object* of the
corresponding complete production, including in a truncated turn. -/
theorem complete_sound (v : Vocab) (ts : Tools) (xs : List (Array TokenId)) (e : Option End)
    {i : Nat} {c : Call} (h : ((new v ts).collected xs e).output.calls[i]? = some c)
    (done : c.complete = true) :
    ∃ a, (Spec.run v ts (flatten xs) e).document.history.calls[i]? = some a ∧
      c = a.closed ts i ∧ c.name = a.name ∧ c.registered = registered ts a.name ∧
      c.arguments = Spec.objectText (schemaOf ts a.name) a.fields ∧
      Glimmer.JsonText.classify c.arguments = some .object := by
  rw [collected_correct] at h
  obtain ⟨a,pos,rfl⟩ := Spec.Document.complete _ _ h done
  exact ⟨a,pos,rfl,rfl,rfl,Spec.arguments_eq ..,by rw [Spec.arguments_eq, Spec.object_valid]⟩

theorem complete_decodes (v : Vocab) (ts : Tools) (xs : List (Array TokenId)) (e : Option End)
    {i : Nat} {c : Call} (h : ((new v ts).collected xs e).output.calls[i]? = some c)
    (done : c.complete = true) : ∃ pairs, c.decoded? = some (.obj pairs) := by
  obtain ⟨a,_,_,_,_,args,_⟩ := complete_sound v ts xs e h done
  obtain ⟨pairs,ok⟩ := Spec.object_decodes (schemaOf ts a.name) a.fields
  exact ⟨pairs,by rw [Call.decoded?, ite_eq_left done, args, ← Json.parse, ok]; rfl⟩

end Glm53.Parser
