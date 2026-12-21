import Glm53.Machine
import Glm53.Spec
import Glimmer.Proof.Emit

/-! The refinement map forgets complete values, duplicate spellings,
inactive schemas and all past calls. In particular a string can be
forgotten in the middle of a field, once no continuation can change its type. -/
namespace Glm53.Spec

@[simp] theorem summary_add (ts : Tools) (c : Invocation) (f : Argument) :
    (c.add f).summary ts = (c.summary ts).add (schemaOf ts c.name) f := by
  simp [Invocation.summary, Invocation.add]

theorem string_admitted (p : Property) (h : p.plan ≠ .json) : p.mismatch .string = false := by
  unfold Property.plan at h
  simp only [Property.mismatch, Bool.not_eq_false']
  by_cases e : Glimmer.Hint.onlyString p.hint = true
  · exact Glimmer.Hint.admits_string _ e
  simp only [e] at h
  cases eq : p.hint with
  | none => rfl
  | some ks =>
    simp [eq, Glimmer.Hint.hasString] at h
    simp [Glimmer.Hint.admits]
    exact h

@[simp] theorem cursor_append (s t : String) : cursor (s ++ t) = (cursor s).run t :=
  Glimmer.JsonText.Cursor.run_append ..

@[simp] theorem cursor_empty : cursor "" = {} := by simp [cursor]

theorem forced_value (p : Property) (s : String) (e : p.plan = .infer)
    (h : (cursor s).forced p.alternatives = true) :
    value p s = stringValue s := by
  simp only [value, e, stringValue]
  exact Glimmer.JsonText.Cursor.forced_text _ _ h

def smallField (k : String) (p : Property) (s : String) : Field :=
  match p.plan with
  | .string => .escaped k
  | .json => .json k p (cursor s)
  | .infer =>
    if (cursor s).forced p.alternatives then .escaped k else .infer k p s (cursor s)

def context (ts : Tools) (c : Invocation) : Context :=
  ⟨schemaOf ts c.name, .ofList (c.summary ts).keys⟩

def store (ts : Tools) (c : Invocation) (f : Argument) : Context × Field :=
  let ctx := context ts c
  if (c.summary ts).keys.contains f.key then (ctx, .skip)
  else
    let p := Property.get ctx.root f.key
    ({ctx with keys := ctx.keys.insert f.key}, smallField f.key p f.raw)

def stage (ts : Tools) : Stage → Mode Context Field
  | .body ch => .body ch
  | .name s => .name s
  | .arguments c => .arguments (context ts c)
  | .key c k => .key (context ts c) k
  | .beforeValue c k => .beforeValue (context ts c) k
  | .value c f => .value (store ts c f).1 (store ts c f).2
  | .afterCall => .afterCall

def compact (ts : Tools) (d : Document) : Machine :=
  ⟨d.history.calls.length, stage ts d.stage, d.halt⟩

theorem compact_status (ts : Tools) (d : Document) (b : Nat) :
    (compact ts d).mode.status (compact ts d).closed (compact ts d).halt b = d.status b := by
  obtain ⟨h,m,e⟩ := d
  cases m <;> try rfl
  case body ch => cases ch <;> rfl

private theorem named_refines (ts : Tools) (h : History) (s : String) (f : Follow) :
    Prod.map (compact ts) id (named ts h s f) = Machine.beginCall ts h.calls.length s f := by
  cases f <;>
    simp only [named, Machine.beginCall] <;> split
  all_goals first | rfl | simp [Prod.map,compact,stage,Invocation.summary,Summary.initial,
    close, Summary.missing, Machine.advance, next, History.close, registered,
    schemaOf, Context.missing]

private theorem close_refines (ts : Tools) (h : History) (c : Invocation) :
    Prod.map (compact ts) id (close ts h c) =
    Machine.advance (h.calls.length+1) .afterCall [.close h.calls.length (context ts c).missing] := by
  simp [close, Prod.map, compact, stage, History.close, next, Machine.advance,
    context, Context.missing, Summary.missing]

private theorem parameter_refines (ts : Tools) (h : History) (c : Invocation) (k : String) :
    Prod.map (compact ts) id (parameter ts h c k) =
      Machine.beginValue h.calls.length (context ts c) k := by
  simp only [parameter, Machine.beginValue, context, Std.HashSet.contains_ofList,
    Std.HashSet.isEmpty_ofList, Prod.map, compact, next, id_eq, stage, store, smallField]
  split
  · rfl
  · cases e : (Property.get (schemaOf ts c.name) k).plan <;>
      simp [Machine.advance]

private theorem raw_refines (ts : Tools) (h : History) (c : Invocation) (f : Argument)
    (s : String) :
    Prod.map (compact ts) id (raw ts h c f s) =
      Machine.data h.calls.length (store ts c f).1 (store ts c f).2 s := by
  by_cases known : f.key ∈ (c.summary ts).keys
  · simp [raw, known, Prod.map, compact, next, stage, store, Argument.push, Machine.data,
      Machine.advance]
  let p := Property.get (schemaOf ts c.name) f.key
  cases e : p.plan with
  | string =>
    unfold p at e
    simp [raw, known, Prod.map, compact, next, stage, store, context, Argument.push, Machine.data,
      smallField, dataLabels, e, Machine.advance]
  | json =>
    unfold p at e
    cases ok : JsonPrefix.viable ((cursor f.raw).run s) <;>
      simp [raw, known, Prod.map, compact, next, stage, store, context, Argument.push, Machine.data,
        smallField, dataLabels, e, ok, Machine.advance, reject, Machine.fail]
  | infer =>
    by_cases forced : (cursor f.raw).forced p.alternatives = true
    · have more := Glimmer.JsonText.Cursor.forced_run _ _ forced s
      unfold p at e forced more
      simp [raw, known, Prod.map, compact, next, stage, store, context, Argument.push,
        Machine.data, smallField, dataLabels, e, forced, more, Machine.advance]
    · unfold p at e forced
      simp [raw, known, Prod.map, compact, next, stage, store, context, Argument.push,
        Machine.data, smallField, dataLabels, e, forced, Machine.advance]
      split <;> rfl

private theorem insert_key (ks : List String) (k : String) :
    Std.HashSet.ofList (ks ++ [k]) = (Std.HashSet.ofList ks).insert k := by
  rw [Std.HashSet.ofList_eq_insertMany_empty, Std.HashSet.insertMany_append,
    Std.HashSet.insertMany_list_singleton, ← Std.HashSet.ofList_eq_insertMany_empty]

private theorem end_refines (ts : Tools) (h : History) (c : Invocation) (f : Argument) :
    Prod.map (compact ts) id (fieldEnd ts h c f) =
      Machine.endValue h.calls.length (store ts c f).1 (store ts c f).2 := by
  by_cases known : (c.summary ts).keys.contains f.key = true
  · simp only [fieldEnd, known, ↓reduceIte, Prod.map, next, compact, id_eq, stage, store,
      context, summary_add, Summary.add, Summary.duplicate]
    rfl
  let p := Property.get (schemaOf ts c.name) f.key
  have ctx : context ts (c.add f) =
      {context ts c with keys := (context ts c).keys.insert f.key} := by
    simp only [context, summary_add, Summary.add, known, Bool.false_eq_true, ↓reduceIte, insert_key]
    rfl
  have prop : (context ts c).root = schemaOf ts c.name := rfl
  simp only [fieldEnd, known, Bool.false_eq_true, ↓reduceIte, store, prop]
  rw [← show p = Property.get (schemaOf ts c.name) f.key from rfl]
  cases e : p.plan with
  | string =>
    have adm := string_admitted p (by simp [e])
    simp [valid, e, smallField, Machine.endValue, compact, Prod.map, next, stage, ctx, prop, endLabel,
      value, suffix, stringValue, adm, Machine.advance]
  | json =>
    have q : (cursor f.raw).finish = Glimmer.JsonText.classify f.raw := rfl
    simp at known
    cases cls : Glimmer.JsonText.classify f.raw <;>
      simp [valid, e, smallField, Machine.endValue, compact, Prod.map, next, stage, ctx,
        endLabel, value, suffix, q, cls, Machine.advance, reject, Machine.fail, store, known,
        prop, show Property.get (schemaOf ts c.name) f.key = p by rfl]
  | infer =>
    by_cases forced : (cursor f.raw).forced p.alternatives = true
    · have adm := string_admitted p (by simp [e])
      simp [valid, e, smallField, Machine.endValue, compact, Prod.map, next, stage, ctx, prop, endLabel,
        forced_value p _ e forced, suffix, forced, stringValue, adm, Machine.advance]
    · have q : (cursor f.raw).finish = Glimmer.JsonText.classify f.raw.trimAscii.copy :=
        Glimmer.JsonText.Cursor.classify_trim f.raw
      simp [valid, e, smallField, Machine.endValue, compact, Prod.map, next, stage, ctx, prop, endLabel,
        value, suffix, forced, Glimmer.encodeValue, q, Machine.advance]

private theorem char_refines (ts : Tools) (h : History) (m : Stage) (x : Char) :
    Prod.map (compact ts) id (production ts h m (.char x)) =
      Machine.char h.calls.length ts x (stage ts m) := by
  cases m with
  | body ch => cases ch <;> rfl
  | value c f => exact raw_refines ..
  | key c k => simp only [production, key, String.append_singleton]; rfl
  | name s =>
    simp only [production, name, Machine.char, stage, String.append_singleton]
    repeat' split
    all_goals first | rfl | exact named_refines ..
  | _ =>
    simp only [production, arguments, beforeValue, afterCall, Machine.char, stage]
    split <;> rfl

private theorem tag_refines (ts : Tools) (h : History) (m : Stage) (t : Tag) :
    Prod.map (compact ts) id (production ts h m (.tag t)) =
      Machine.marker h.calls.length ts t (stage ts m) := by
  cases m with
  | body ch => cases ch <;> cases t <;> rfl
  | value c f => cases t <;> first | exact end_refines .. | exact raw_refines ..
  | beforeValue c k => cases t <;> first | rfl | exact parameter_refines ..
  | arguments c => cases t <;> first | rfl | exact close_refines ..
  | name s =>
    cases t <;> try rfl
    case endCall => exact named_refines ts h s .close
    case key => exact named_refines ts h s .key
  | _ => cases t <;> rfl

theorem refines (ts : Tools) : Kaze.Rule.Refines (read ts) (Machine.step ts) (compact ts) := by
  rintro ⟨h,m,_|e⟩ x
  · cases x with
    | char c => exact char_refines ..
    | tag t => exact tag_refines ..
    | error => rfl
    | finish r b =>
      cases m <;> try rfl
      case body ch => cases ch <;> rfl
  · cases x <;> rfl

theorem read_word (ts : Tools) (xs : List Glyph) :
    Prod.map (compact ts) id (Kaze.Rule.trace (read ts) {} xs) =
      Kaze.Rule.trace (Machine.step ts) {} xs :=
  (refines ts).trace_eq {} xs

end Glm53.Spec
