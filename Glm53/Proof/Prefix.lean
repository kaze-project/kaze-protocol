import Glm53.Proof.Viable
import Glm53.Proof.Calls

namespace Glm53.Spec

def Possible (ts : Tools) (d : Document) : Prop :=
  match d.stage with
  | .value c f => f.key ∉ (c.summary ts).keys →
      (Property.get (schemaOf ts c.name) f.key).plan = .json →
      JsonPrefix.viable (cursor f.raw) = true
  | _ => True

private theorem raw_possible (ts : Tools) (h : History) (c : Invocation) (f : Argument)
    (s : String) (ok : Possible ts ⟨h,.value c f,none⟩) :
    Possible ts (raw ts h c f s).1 := by
  simp only [raw]
  split
  · next old => simp at old; simp [Possible,next,Argument.push,old]
  · split
    · exact ok
    · next good =>
      simp [Possible, next, Argument.push] at good ⊢
      exact fun _ => good

private theorem begin_possible (ts : Tools) (h : History) (c : Invocation) (k : String) :
    Possible ts (parameter ts h c k).1 := by
  simp [Possible,parameter,next,JsonPrefix.viable]

private theorem end_possible (ts : Tools) (h : History) (c : Invocation) (f : Argument)
    (ok : Possible ts ⟨h,.value c f,none⟩) : Possible ts (fieldEnd ts h c f).1 := by
  simp only [fieldEnd]
  repeat' split
  all_goals first | trivial | exact ok

private theorem named_possible (ts : Tools) (h : History) (s : String) (f : Follow) :
    Possible ts (named ts h s f).1 := by
  cases f <;> simp only [named] <;> split <;> trivial

private theorem production_possible (ts : Tools) (h : History) (m : Stage) (g : Glyph)
    (ok : Possible ts ⟨h,m,none⟩) : Possible ts (production ts h m g).1 := by
  cases m with
  | value c f =>
    cases g with
    | tag t => cases t <;> first | exact end_possible ts h c f ok | exact raw_possible ts h c f _ ok
    | char => exact raw_possible ts h c f _ ok
    | _ => exact ok
  | beforeValue c k =>
    cases g with
    | tag t => cases t <;> first | trivial | exact begin_possible ts h c k
    | char => simp only [production,beforeValue]; split <;> trivial
    | _ => trivial
  | name s =>
    cases g with
    | tag t =>
      cases t <;> try trivial
      case key => exact named_possible ts h s .key
      case endCall => exact named_possible ts h s .close
    | char =>
      simp only [production,name]
      repeat' split
      all_goals first | trivial | exact named_possible ts h s .space
    | _ => trivial
  | _ =>
    cases g with
    | tag t => cases t <;> trivial
    | char =>
      simp only [production,body,key,arguments,afterCall]
      all_goals first | trivial | split <;> trivial
    | _ => trivial

theorem possible_step (ts : Tools) (d : Document) (g : Glyph) (ok : Possible ts d) :
    Possible ts (read ts d g).1 := by
  obtain ⟨h,m,_|e⟩ := d
  · cases g with
    | char x => exact production_possible ts h m (.char x) ok
    | tag t => exact production_possible ts h m (.tag t) ok
    | _ => exact ok
  · cases g <;> exact ok

theorem possible_trace (ts : Tools) (xs : List Glyph) (d : Document) (ok : Possible ts d) :
    Possible ts (Kaze.Rule.trace (read ts) d xs).1 := by
  induction xs generalizing d with
  | nil => exact ok
  | cons x xs ih => exact ih _ (possible_step ts d x ok)

private theorem extend_value (p : Property) (raw : String)
    (ok : p.plan = .json → JsonPrefix.viable (cursor raw) = true) :
    ∃ s t, committed p raw ++ t = (value p s).json := by
  by_cases typed : p.plan = .json
  · obtain ⟨x,k,h⟩ := (JsonPrefix.prefix_iff raw).mp (ok typed)
    exact ⟨raw ++ x,x,by simp [committed,value,typed,h]⟩
  · exact ⟨raw,suffix p raw,finish_value p raw (by simp [valid,typed])⟩

def ObjectPrefix (s : String) : Prop :=
  ∃ more, Glimmer.JsonText.classify (s ++ more) = some .object

theorem Invocation.object (a : Invocation) (ts : Tools) (i : Nat) :
    Glimmer.JsonText.classify (a.closed ts i).arguments = some .object := by
  rw [arguments_eq,object_valid]

theorem Invocation.partial_object (a : Invocation) (ts : Tools) (i : Nat) :
    ObjectPrefix (a.snapshot ts i).arguments :=
  ⟨"}",a.object ts i⟩

theorem Invocation.live_object (a : Invocation) (ts : Tools) (i : Nat) (f : Argument)
    (ok : f.key ∉ (a.summary ts).keys → (Property.get (schemaOf ts a.name) f.key).plan = .json →
      JsonPrefix.viable (cursor f.raw) = true) : ObjectPrefix (a.live ts i f).arguments := by
  by_cases old : f.key ∈ (a.summary ts).keys
  · simpa [live,Summary.partialValue,Summary.call,Summary.duplicate,old,snapshot] using
      a.partial_object ts i
  · obtain ⟨s,t,he⟩ := extend_value _ _ (ok old)
    let b := a.add ⟨f.key,s⟩
    refine ⟨t ++ "}", ?_⟩
    have e : (a.live ts i f).arguments ++ (t ++ "}") = (b.closed ts i).arguments := by
      simp [b, live, Summary.partialValue, closed, Summary.closed, Summary.call, summary_add,
        Summary.add, old, ← he, String.append_assoc]
    rw [e,object]

theorem Document.arguments_prefix (d : Document) (ts : Tools) (ok : Possible ts d)
    {i : Nat} {c : Call} (h : (d.output ts).calls[i]? = some c) : ObjectPrefix c.arguments := by
  rw [lookup,slot] at h
  split at h
  · obtain ⟨history,m,e⟩ := d
    cases m <;> simp [current] at h <;> subst c
    case value => exact Invocation.live_object _ ts history.calls.length _ ok
    all_goals exact Invocation.partial_object ..
  · obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨"",by rw [String.append_empty,a.object]⟩

end Glm53.Spec

/-- Even on cancellation or error, the *committed* argument bytes can
always be extended to a valid JSON object. No such completion is invented
or offered for execution. -/
theorem Glm53.Parser.arguments_prefix (v : Vocab) (ts : Tools) (xs : List (Array TokenId))
    (e : Option End) {i : Nat} {c : Call}
    (h : ((new v ts).collected xs e).output.calls[i]? = some c) :
    ∃ more, Glimmer.JsonText.classify (c.arguments ++ more) = some .object := by
  rw [collected_correct] at h
  let wire := Spec.expand v (flatten xs) ++ Spec.ending e
  have ok := Spec.possible_trace ts (Kaze.Rule.trace Spec.unicode [] wire).2 {} trivial
  exact Spec.Document.arguments_prefix _ ts ok h
