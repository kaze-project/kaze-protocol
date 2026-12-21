import Glimmer.Spec.Arguments
import Glimmer.Proof.Calls

namespace Glimmer.Spec
open Kaze

/-- Already committed portion of this value (not including the key). -/
def Field.committed (f : Field) : String :=
  if f.stream then "\"" ++ JsonText.escape f.spelling else ""

theorem Field.committed_step (f : Field) (n : Nat) (s : String) :
    f.committed ++ Event.fragments n (f.events n s) = (f.push s).committed := by
  by_cases e : f.stream = true
  · simp [committed, events, e, f.stream_more _ e, Event.argumentAt, Event.index?,
      Event.arguments, JsonText.escape_append, String.append_assoc]
  · by_cases b : (f.push s).stream = true
    · simp [committed, events, e, b, Event.fragments, Event.argumentAt, Event.index?,
        Event.arguments, JsonText.escape_append, String.append_assoc, String.join_cons, String.join_nil]
    · simp [committed, events, e, b, Event.argumentAt, Event.index?, Event.arguments]

theorem Field.committed_end (f : Field) (n : Nat) (r : Bool) :
    f.committed ++ Event.fragments n [endField n f r] = (encodeValue f.hint f.spelling).json := by
  by_cases e : f.stream = true
  · simp [committed, endField, e, f.verbatim e, Event.argumentAt, Event.index?,
      Event.arguments, JsonText.quote]
  · simp [committed, endField, e, Event.argumentAt, Event.index?, Event.arguments]

private theorem data_trace (ts : Tools) (n : Nat) (r : String) (root : Json) (ks : List String)
    (f : Field) (chunks : List String) :
    let y := Rule.trace (emit ts) (.call n r root ks (some f)) (chunks.map Item.data)
    y.1 = .call n r root ks (some (f.push (String.join chunks))) ∧
      f.committed ++ Event.fragments n y.2 = (f.push (String.join chunks)).committed := by
  induction chunks generalizing f with
  | nil => simp [Field.push, String.join_nil]
  | cons c cs ih =>
    have step := ih (f.push c)
    have eq : (f.push c).push (String.join cs) = f.push (String.join (c :: cs)) := by
      simp [Field.push, String.join_cons]
    simp only [List.map_cons, Rule.trace, emit, step.1, Event.fragments_append,
      ← String.append_assoc, Field.committed_step, step.2, eq, and_self]

theorem ignored_trace (ts : Tools) (n : Nat) (r : String) (root : Json) (ks : List String)
    (chunks : List String) :
    Rule.trace (emit ts) (.call n r root ks none) (chunks.map Item.data) =
      (.call n r root ks none, []) := by
  induction chunks with
  | nil => rfl
  | cons c cs ih => simp [Rule.trace, emit, ih]

private theorem init_field (n : Nat) (k : String) (first : Bool) (p : Schema.Property) :
    Event.fragments n [.field n k first (Hint.onlyString p.hint) p.unexpected] =
      Event.fieldPrefix k first ++ (Field.mk k p.hint []).committed := by
  simp [Event.argumentAt, Event.index?, Event.arguments, Field.committed, Field.spelling]

private theorem repeat_key (ts : Tools) (n : Nat) (r : String) (root : Json) (ks : List String)
    (p : Parameter) (h : ks.contains p.key = true) :
    Rule.trace (emit ts) (.call n r root ks none) p.items =
      (.call n r root ks none, [.duplicate n p.key]) := by
  simp only [Parameter.items, List.cons_append, Rule.trace, emit, h, ↓reduceIte,
    Rule.trace_append, ignored_trace, List.cons_append, List.nil_append]

private theorem new_key (ts : Tools) (n : Nat) (r : String) (root : Json) (ks : List String)
    (p : Parameter) (h : ¬ks.contains p.key = true) :
    let y := Rule.trace (emit ts) (.call n r root ks none) p.items
    y.1 = .call n r root (ks ++ [p.key]) none ∧
    Event.fragments n y.2 = (if ks.isEmpty then "{" else ", ") ++ p.memberText root := by
  let init := Field.mk p.key (Schema.property root p.key).hint []
  have d := data_trace ts n r root (ks ++ [p.key]) init p.pieces
  dsimp only [init] at d
  simp only [Parameter.items, List.cons_append, Rule.trace, emit, h, Bool.false_eq_true, ↓reduceIte,
    Rule.trace_append, d.1, List.nil_append, List.append_nil, true_and]
  rw [← List.singleton_append, Event.fragments_append, Event.fragments_append, init_field]
  rw [String.append_assoc]
  conv => lhs; rhs; rw [← String.append_assoc, d.2, Field.committed_end]
  simp [Event.fieldPrefix, Parameter.memberText, Field.spelling, Field.push, -String.toList_join, String.append_assoc]

private def remaining (first : Bool) : List String → String
  | [] => if first then "{}" else "}"
  | s :: ss => (if first then "{" else ", ") ++ s ++ remaining false ss

private theorem remaining_eq (first : Bool) (ss : List String) :
    remaining first ss =
      (if first then "{" else if ss.isEmpty then "" else ", ") ++
      String.intercalate ", " ss ++ "}" := by
  induction ss generalizing first with
  | nil => cases first <;> simp [remaining] <;> decide
  | cons s ss ih =>
    rw [remaining, ih]
    cases ss <;> simp [String.intercalate_cons_cons, String.append_assoc]

private theorem parameters_exact (ts : Tools) (n : Nat) (r : String) (root : Json)
    (ks : List String) (ps : List Parameter) :
    let y := Rule.trace (emit ts) (.call n r root ks none)
      (ps.flatMap Parameter.items ++ [.endInvoke])
    y.1 = .between (n+1) r ∧
    Event.fragments n y.2 = remaining ks.isEmpty (members root ks ps) := by
  induction ps generalizing ks with
  | nil =>
    simp [Rule.trace, emit, Event.argumentAt, Event.index?, Event.arguments, remaining, members]
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.append_assoc, Rule.trace_append _ _ p.items,
      Event.fragments_append, members]
    by_cases e : ks.contains p.key = true
    · simp only [repeat_key ts n r root ks p e, e, ↓reduceIte, Event.fragments_single]
      simpa [Event.argumentAt, Event.index?, Event.arguments] using ih ks
    · have good := new_key ts n r root ks p e
      simp only [good.1, good.2, e, Bool.false_eq_true, ↓reduceIte, remaining]
      have notEmpty : (ks ++ [p.key]).isEmpty = false := by cases ks <;> rfl
      rw [(ih _).1, (ih _).2, notEmpty]
      exact ⟨rfl, rfl⟩

/-- The delivered JSON for a closed invocation is the object built directly
from the complete raw fields. All key multiplicities, chunk boundaries,
schemas, tool name normalizations and omitted last parameter closes are allowed. -/
theorem invocation_exact (ts : Tools) (n : Nat) (recipient name : String) (ps : List Parameter) :
    let y := Rule.trace (emit ts) (.between n recipient) (invocation name ps)
    let info := Tools.describe ts recipient name
    y.1 = .between (n + 1) recipient ∧
    y.2.head? = some (.start n info) ∧
    Event.fragments n y.2 = objectText (schemaOf ts info.name) ps := by
  have h := parameters_exact ts n recipient (schemaOf ts (Tools.describe ts recipient name).name) [] ps
  simp only [invocation, List.cons_append, Rule.trace, emit, h.1, List.nil_append,
    List.head?_cons, true_and]
  rw [← List.singleton_append, Event.fragments_append, Event.fragments_single, h.2, remaining_eq]
  simp [Event.argumentAt, Event.index?, Event.arguments, objectText]

end Glimmer.Spec
