import Glm53.Proof.Refine
import Glm53.Output

/-! At *every* position, consuming the delta labels yields exactly the
whole-document view. This also covers half a field or a failure, when
the actual open call can be inspected but is not executable. -/
namespace Glm53.Spec

private theorem last_modify (h : History) (ts : Tools) (c : Call) (f : Call → Call) :
    ((h.output ts).calls.push c).modify h.calls.length f = (h.output ts).calls.push (f c) := by
  have e : (h.output ts).calls.size = h.calls.length := by simp [History.output]
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_modify, Array.getElem?_push, e]
  by_cases eq : i = h.calls.length
  · simp [eq]
  · simp [eq, Ne.symm eq]

private theorem close_output (h : History) (ts : Tools) (c : Invocation) :
    (h.close c).output ts =
      {h.output ts with calls := (h.output ts).calls.push (c.closed ts h.calls.length)} := by
  simp [History.close, History.output, List.mapIdx_append]

private theorem note_array (xs : List Issue) (b : Bool) (i : Issue) :
    (Summary.note xs b i).toArray = if b then xs.toArray.push i else xs.toArray := by
  cases b <;> simp [Summary.note]

private theorem start_snapshot (ts : Tools) (i : Nat) (s : String) :
    Call.start i s (registered ts s) = (Invocation.mk s []).snapshot ts i := by
  cases e : registered ts s <;>
    simp [Call.start, Invocation.snapshot, Invocation.summary, Summary.initial, Summary.call, e]

private theorem end_snapshot (ts : Tools) (i : Nat) (c : Invocation) :
    (c.snapshot ts i).add (.close i ((c.summary ts).missing (schemaOf ts c.name))) =
      c.closed ts i := by
  simp [Call.add, Invocation.snapshot, Invocation.closed, Summary.closed, Summary.call, Event.arguments]

def Projects (ts : Tools) (d : Document) (r : Production) : Prop :=
  r.2.foldl Output.add (d.output ts) = r.1.output ts

private theorem close_projects (ts : Tools) (h : History) (c : Invocation) :
    Projects ts ⟨h,.arguments c,none⟩ (close ts h c) := by
  simp [Projects, close, next, Document.output, Document.current, Output.add, last_modify,
    end_snapshot, close_output]

private theorem named_projects (ts : Tools) (h : History) (s : String) (f : Follow) :
    Projects ts ⟨h,.name s,none⟩ (named ts h s f) := by
  simp only [named]
  split
  · rfl
  · cases f <;>
      simp [Projects, close, next, Document.output, Document.current, Output.add, last_modify,
        close_output, start_snapshot]
    exact congrArg (h.output ts).calls.push (end_snapshot ts h.calls.length ⟨s,[]⟩)

private theorem parameter_projects (ts : Tools) (h : History) (c : Invocation) (k : String) :
    Projects ts ⟨h,.beforeValue c k,none⟩ (parameter ts h c k) := by
  simp only [parameter, Projects, next, Document.output, Document.current]
  split
  · next known =>
    simp only [List.foldl_cons, List.foldl_nil, Output.add, last_modify, Invocation.live,
      Summary.partialValue, known, ↓reduceIte, Invocation.snapshot]
    simp [Call.add, Summary.duplicate, Summary.call, Event.arguments]
  · next fresh =>
    simp only [List.foldl_cons, List.foldl_nil, Output.add, last_modify, Invocation.live,
      Summary.partialValue, fresh, Bool.false_eq_true, ↓reduceIte, Invocation.snapshot]
    cases e : (Property.get (schemaOf ts c.name) k).plan <;>
      simp [Call.add, Summary.call, Summary.member, Event.arguments, Event.memberPrefix, e, committed,
        note_array, String.append_assoc]

private theorem labels_fold (ts : Tools) (h : History) (c : Call)
    (p : Property) (s x : String) :
    (dataLabels h.calls.length p s x).foldl Output.add
        {h.output ts with calls := (h.output ts).calls.push c} =
      {h.output ts with calls := (h.output ts).calls.push ((dataLabels h.calls.length p s x).foldl Call.add c)} := by
  unfold dataLabels
  repeat' split
  all_goals simp [Output.add, last_modify]

private theorem live_data (ts : Tools) (n : Nat) (c : Invocation) (f : Argument) (s : String)
    (fresh : f.key ∉ (c.summary ts).keys) :
    (dataLabels n (Property.get (schemaOf ts c.name) f.key) f.raw s).foldl Call.add
      (c.live ts n f) = c.live ts n (f.push s) := by
  let p := Property.get (schemaOf ts c.name) f.key
  simp [Invocation.live, Summary.partialValue, Argument.push, fresh, ← show p = Property.get (schemaOf ts c.name) f.key from rfl]
  cases e : p.plan with
  | string | json =>
    simp [dataLabels, e, committed, Call.add, Summary.call, Event.arguments, String.append_assoc,
      Glimmer.JsonText.escape_append]
  | infer =>
    by_cases forced : (cursor f.raw).forced p.alternatives = true
    · have more := Glimmer.JsonText.Cursor.forced_run _ _ forced s
      simp [dataLabels, e, committed, forced, more, Call.add, Summary.call, Event.arguments,
        String.append_assoc, Glimmer.JsonText.escape_append]
    · cases more : ((cursor f.raw).run s).forced p.alternatives <;>
        simp [dataLabels, e, committed, forced, more, Call.add, Summary.call, Event.arguments,
          String.append_assoc, Glimmer.JsonText.escape_append]

private theorem raw_projects (ts : Tools) (h : History) (c : Invocation) (f : Argument) (s : String) :
    Projects ts ⟨h,.value c f,none⟩ (raw ts h c f s) := by
  by_cases known : f.key ∈ (c.summary ts).keys
  · simp [raw, Projects, next, Document.output, Document.current, Invocation.live, Summary.partialValue,
      Argument.push, known]
  · simp [raw, known]
    split
    · rfl
    · simp only [Projects, next, Document.output, Document.current, labels_fold, live_data _ _ _ _ _ known]

theorem finish_value (p : Property) (s : String) (ok : valid p s = true) :
    committed p s ++ suffix p s = (value p s).json := by
  cases e : p.plan with
  | string => simp [committed, e, suffix, value, stringValue, Glimmer.JsonText.quote]
  | json =>
    cases cls : Glimmer.JsonText.classify s <;> simp [valid, committed, e, suffix, value, cls] at *
  | infer =>
    by_cases b : (cursor s).forced p.alternatives = true
    · simp [committed, suffix, e, b, forced_value p s e b, stringValue, Glimmer.JsonText.quote]
    · simp [committed, suffix, e, b]

private theorem live_end (ts : Tools) (n : Nat) (c : Invocation) (f : Argument)
    (fresh : f.key ∉ (c.summary ts).keys)
    (ok : valid (Property.get (schemaOf ts c.name) f.key) f.raw = true) :
    (c.live ts n f).add (endLabel n (Property.get (schemaOf ts c.name) f.key) f) =
      (c.add f).snapshot ts n := by
  simp [Invocation.snapshot, Invocation.live, Summary.partialValue, Summary.add, fresh, Call.add,
    Summary.call, endLabel, Event.arguments, note_array, String.append_assoc, finish_value _ _ ok]
  exact ⟨rfl,rfl⟩

private theorem fieldEnd_projects (ts : Tools) (h : History) (c : Invocation) (f : Argument) :
    Projects ts ⟨h,.value c f,none⟩ (fieldEnd ts h c f) := by
  by_cases known : f.key ∈ (c.summary ts).keys
  · simp [fieldEnd, known, Projects, next, Document.output, Document.current, Invocation.live,
      Invocation.snapshot, Summary.partialValue, Summary.add]
    rfl
  · simp [fieldEnd, known]
    split
    · next ok =>
      have e := live_end ts h.calls.length c f known ok
      unfold endLabel at e
      simp only [Projects, next, Document.output, Document.current, List.foldl_cons, List.foldl_nil,
        endLabel, Output.add, last_modify, e]
    · rfl

private theorem char_projects (ts : Tools) (h : History) (m : Stage) (x : Char) :
    Projects ts ⟨h,m,none⟩ (production ts h m (.char x)) := by
  cases m with
  | body ch => cases ch <;> rfl
  | value c f => exact raw_projects ..
  | key => rfl
  | name s =>
    simp only [production, name]
    repeat' split
    all_goals first | rfl | exact named_projects ts h s .space
  | _ => simp only [production, arguments, beforeValue, afterCall]; split <;> rfl

private theorem tag_projects (ts : Tools) (h : History) (m : Stage) (t : Tag) :
    Projects ts ⟨h,m,none⟩ (production ts h m (.tag t)) := by
  cases m with
  | body ch => cases ch <;> cases t <;> rfl
  | value c f => cases t <;> first | exact fieldEnd_projects .. | exact raw_projects ..
  | beforeValue c k => cases t <;> first | rfl | exact parameter_projects ..
  | arguments c => cases t <;> first | rfl | exact close_projects ..
  | name s =>
    cases t <;> try rfl
    case endCall => exact named_projects ts h s .close
    case key => exact named_projects ts h s .key
  | _ => cases t <;> rfl

theorem read_projects (ts : Tools) (d : Document) (x : Glyph) :
    Projects ts d (read ts d x) := by
  obtain ⟨h,m,_|e⟩ := d
  · cases x with
    | char => exact char_projects ..
    | tag => exact tag_projects ..
    | _ => rfl
  · cases x <;> rfl

theorem project_word (ts : Tools) (d : Document) (xs : List Glyph) :
    Projects ts d (Kaze.Rule.trace (read ts) d xs) := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    have e := read_projects ts d x
    unfold Projects at *
    simp only [Kaze.Rule.trace, List.foldl_append, e]
    exact ih _

theorem run_projects (v : Vocab) (ts : Tools) (ids : List TokenId) (e : Option End) :
    let d := run v ts ids e
    d.events.foldl Output.add {} = d.document.output ts :=
  project_word ts {} (Kaze.Rule.trace unicode [] (expand v ids ++ ending e)).2

end Glm53.Spec
