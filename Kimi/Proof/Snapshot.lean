import Kimi.Spec
import Kaze.Proof.Stream
import Glimmer.Proof.JsonText

/-! Replaying events is equivalent to direct publication of the entire
call history, including its unique (possibly invalid) unfinished suffix. -/
namespace Kimi.Spec
open Glimmer.JsonText (quote escape)

private theorem intercalate_snoc (x : String) (xs : List String) (z : String) :
    String.intercalate "," (x :: (xs ++ [z])) =
    String.intercalate "," (x :: xs) ++ "," ++ z := by
  induction xs generalizing x with
  | nil => simp [String.intercalate_cons_cons]
  | cons y ys ih =>
    simp only [List.cons_append, String.intercalate_cons_cons, ih, String.append_assoc]

theorem unfinished_snoc (fs : List Field) (f : Field) :
    unfinished (fs ++ [f]) =
      unfinished fs ++ (if fs.isEmpty then "{" else ",") ++ f.member := by
  cases fs with
  | nil => simp [unfinished, interior]
  | cons x xs =>
    simp only [unfinished, interior, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, String.append_assoc]
    rw [intercalate_snoc]
    simp [String.append_assoc]

theorem finish_fields (fs : List Field) :
    unfinished fs ++ (if fs.isEmpty then "{}" else "}") = objectText fs := by
  cases fs <;> simp [unfinished, objectText, interior]

private theorem modify_last (a : Array Call) (v : Call) (f : Call → Call) :
    (a.push v).modify a.size f = a.push (f v) := by
  apply Array.ext_getElem?
  intro i
  by_cases e : i = a.size
  · subst i
    rw [Array.getElem?_modify]
    simp
  · simp [Array.getElem?_modify, Array.getElem?_push, e, Ne.symm e]

def doneCalls (ts : Tools) (past : List (Invocation Args)) :=
  (past.mapIdx (closedCall ts)).toArray

private theorem slots_active (ts : Tools) (past : List (Invocation Args)) (c : Invocation Draft)
    (n : Nat) :
    (Ledger.mk past (some c) n).slots ts =
      (doneCalls ts past).push (openCall ts past.length c) := rfl

private theorem slots_closed (ts : Tools) (past : List (Invocation Args)) (c : Invocation Args)
    (n : Nat) :
    (Ledger.mk (past ++ [c]) none n).slots ts =
      (doneCalls ts past).push (closedCall ts past.length c) := by
  simp [Ledger.slots, doneCalls, List.mapIdx_append]

private theorem record_last (ts : Tools) (past : List (Invocation Args))
    (v : Call) (f : Call → Call) :
    ((doneCalls ts past).push v).modify past.length f =
      (doneCalls ts past).push (f v) := by
  have h : past.length = (doneCalls ts past).size := by simp [doneCalls]
  exact h ▸ modify_last (doneCalls ts past) v f

private theorem field_close (ts : Tools) (i : Nat) (name : String) (ix : Option String)
    (fs : List Field) (k : String) (ty : Ty) (s : String) :
    let f := Field.mk k ty s
    (openCall ts i ⟨name, ix, .field fs k ty s⟩).record (.endValue i (.field k ty) f.actual) =
    openCall ts i ⟨name, ix, .fields (fs ++ [f])⟩ := by
  by_cases e : (ty == .string) = true <;>
    simp [openCall, Call.record, Invocation.info, Draft.text, Draft.problem,
      unfinished_snoc, Field.member, Field.value, Event.arguments, Source.quoted,
      Source.ty, check, Check.add, quote, e, String.append_assoc]

def afterText (ch : Channel) (before : String) (x : Item) := before ++ projection ch [x]

theorem publish_step (ts : Tools) (l : Ledger) (r c : String) (x : Item) :
    let result := emit ts l x
    result.2.foldl Output.add (l.publish ts r c) =
      result.1.publish ts (afterText .reasoning r x) (afterText .response c x) := by
  rcases l with ⟨past, _ | ⟨name, ix, body⟩, n⟩
  · cases x with
    | text ch s => cases ch <;> simp [emit, afterText, projection, Ledger.publish, Output.add]
    | beginCall =>
      simp [emit, afterText, projection, Ledger.publish, Ledger.set, Ledger.slots, Output.add,
        openCall, Invocation.info, Draft.text, Draft.problem, check, unfinished]
    | beginValue src => cases src <;> simp [emit, afterText, projection]
    | _ => simp [emit, afterText, projection, Ledger.publish, Output.add, Ledger.slots]
  cases x with
  | text ch s => cases ch <;> simp [emit, afterText, projection, Ledger.publish, Output.add]
  | beginCall | endTools => simp [emit, afterText, projection]
  | beginValue src =>
    cases body with
    | fields fs =>
      cases src with
      | field k ty =>
        by_cases e : (ty == .string) = true <;>
          simp [emit, afterText, projection, Ledger.publish, Ledger.set, Output.add, slots_active,
            record_last, openCall, Call.record, Invocation.info, Draft.text, Draft.problem,
            Check.enter, Event.arguments, Event.memberStart, e, String.append_assoc]
      | json =>
        cases fs <;>
          simp [emit, afterText, projection, Ledger.publish, Ledger.set, Output.add, slots_active,
            record_last, openCall, Call.record, Invocation.info, Draft.text, Draft.problem,
            check, unfinished, Event.arguments]
    | _ => cases src <;> simp [emit, afterText, projection]
  | data s =>
    cases body with
    | field fs k ty raw =>
      by_cases e : (ty == .string) = true <;>
        simp [emit, afterText, projection, Ledger.publish, Ledger.set, Output.add, slots_active,
          record_last, openCall, Call.record, Invocation.info, Draft.text, Draft.problem,
          Event.arguments, e, Glimmer.JsonText.escape_append, String.append_assoc]
    | raw => simp [emit, afterText, projection, Ledger.publish, Ledger.set, Output.add, slots_active,
        record_last, openCall, Call.record, Invocation.info, Draft.text, Draft.problem, Event.arguments]
    | _ => simp [emit, afterText, projection]
  | endValue =>
    cases body with
    | field => simp [emit, afterText, projection, Ledger.publish, Ledger.set, Output.add,
        slots_active, record_last, field_close]
    | raw => simp [emit, afterText, projection, Ledger.publish, Ledger.set, Output.add,
        slots_active, record_last, openCall, Call.record, Invocation.info, Draft.text, Draft.problem,
        Args.problem, Event.arguments, Source.quoted, Source.ty, show (Ty.object == Ty.string) = false by rfl]
    | _ => simp [emit, afterText, projection]
  | endCall =>
    cases body with
    | fields fs =>
      have h := finish_fields fs
      simp only [emit, afterText, projection, Ledger.publish, Ledger.close, List.foldl_cons,
        List.foldl_nil, Output.add, slots_active, record_last, slots_closed]
      cases fs <;> simp_all [openCall, closedCall, Call.record, Invocation.info, Draft.text,
        Draft.problem, Args.text, Args.problem, Event.arguments]
    | afterRaw =>
      simp [emit, afterText, projection, Ledger.publish, Ledger.close, Output.add, slots_active,
        record_last, slots_closed, openCall, closedCall, Call.record, Invocation.info, Draft.text,
        Draft.problem, Args.text, Event.arguments]
    | _ => simp [emit, afterText, projection]

end Kimi.Spec

namespace Kimi.Spec

theorem projection_append (ch : Channel) (xs ys : List Item) :
    projection ch (xs ++ ys) = projection ch xs ++ projection ch ys := by
  simp [projection]

theorem publish_word (ts : Tools) (l : Ledger) (r c : String) (xs : List Item) :
    let result := Kaze.Rule.trace (emit ts) l xs
    result.2.foldl Output.add (l.publish ts r c) =
      result.1.publish ts (r ++ projection .reasoning xs) (c ++ projection .response xs) := by
  induction xs generalizing l r c with
  | nil => simp [projection]
  | cons x xs ih =>
    simp only [Kaze.Rule.trace, List.foldl_append, publish_step, ih]
    have prepend (ch : Channel) :
        projection ch (x :: xs) = projection ch [x] ++ projection ch xs :=
      projection_append ch [x] xs
    simp only [afterText, prepend, String.append_assoc]

theorem derive_result (ts : Tools) (m : Mode) (wire : List Octet) :
    let d := derive ts m wire
    d.events.foldl Output.add {} = (d.result ts).output := by
  have h := publish_word ts {} "" "" (derive ts m wire).items
  simp only [String.empty_append] at h
  exact h

theorem result_from_events (v : Vocab) (ts : Tools) (m : Mode) (ids : List TokenId)
    (ending : Option End) :
    let d := run v ts m ids ending
    d.events.foldl Output.add {} = (d.result ts).output := by
  exact derive_result ts m _

end Kimi.Spec
