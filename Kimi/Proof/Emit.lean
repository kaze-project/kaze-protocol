import Kimi.Spec
import Kimi.Writer
import Kaze.Proof.Stream
import Glimmer.Proof.JsonPrefix

/-! The fast writer simulates an unbounded history of complete values and
the pending value. In particular, no call payload needs to be kept in RAM. -/
namespace Kimi.Spec
open Glimmer.JsonText (Cursor)

@[simp] theorem check_append (fs : List Field) (f : Field) :
    check (fs ++ [f]) = (check fs).add f := by simp [check]

@[simp] theorem check_keys (fs : List Field) : (check fs).keys = fs.map Field.key := by
  suffices ∀ a, (fs.foldl Check.add a).keys = a.keys ++ fs.map Field.key from this {}
  induction fs with
  | nil => simp
  | cons f fs ih => simp [ih, Check.add, Check.enter]

def members (a : Check) : Members := ⟨Std.HashSet.ofList a.keys, a.problem⟩

def track (ty : Ty) (raw : String) : Cursor :=
  if ty == .string then {} else Cursor.run {} raw

def compactBody : Draft → Body
  | .fields fs => .fields (members (check fs))
  | .field fs key ty s =>
    .field (members ((check fs).enter key)) key ty (track ty s)
  | .raw s => .raw (Cursor.run {} s)
  | .afterRaw s => .afterRaw (Args.raw s).problem

def compactWriter (l : Ledger) : Writer :=
  match l.active with
  | none => .between l.past.length
  | some c => .call l.past.length (compactBody c.body)

@[simp] theorem compact_closed (l : Ledger) :
    (compactWriter l).closed = l.past.length := by
  unfold compactWriter; split <;> rfl

@[simp] theorem compact_current (l : Ledger) :
    (compactWriter l).current = l.active.map fun _ => l.past.length := by
  unfold compactWriter; cases l.active <;> rfl

private theorem enter_key (a : Check) (k : String) :
    members (a.enter k) = (members a).enter k (a.keys.contains k) := by
  simp only [members, Check.enter, Members.enter]
  rw [Std.HashSet.ofList_eq_insertMany_empty, Std.HashSet.insertMany_append,
    Std.HashSet.insertMany_list_singleton, ← Std.HashSet.ofList_eq_insertMany_empty]

@[simp] theorem track_more (ty : Ty) (s t : String) :
    track ty (s ++ t) = Writer.advance ty (track ty s) t := by
  by_cases e : (ty == .string) = true <;> simp [e, track, Writer.advance, Cursor.run_append]

@[simp] theorem track_empty (ty : Ty) : track ty "" = {} := by
  simp [track, Cursor.run, String.foldl_eq_foldl_toList]

@[simp] theorem recognized (k : String) (ty : Ty) (s : String) :
    (Field.mk k ty s).actual = Writer.actual ty (track ty s) := by
  by_cases e : (ty == .string) = true <;> simp [e, Field.actual, Writer.actual, track, Glimmer.JsonText.classify, Cursor.run]

@[simp] theorem checked (a : Check) (k : String) (ty : Ty) (s : String) :
    members (a.add ⟨k, ty, s⟩) =
      (members (a.enter k)).check k ty (Writer.actual ty (track ty s)) := by
  rw [← recognized k]
  rfl

@[simp] theorem empty_members (fs : List Field) :
    (members (check fs)).keys.isEmpty = fs.isEmpty := by
  simp [members, Std.HashSet.isEmpty_ofList]

@[simp] theorem contains_members (fs : List Field) (k : String) :
    (members (check fs)).keys.contains k = (check fs).keys.contains k := by
  rw [members, Std.HashSet.contains_ofList]

private theorem fields_refine (ts : Tools) (past : List (Invocation Args))
    (n : String) (ix : Option String) (fs : List Field) (b : Nat) (src : Source) :
    let w := Ledger.mk past (some ⟨n, ix, .fields fs⟩) b
    Prod.map compactWriter id (emit ts w (.beginValue src)) =
      Writer.step ts (compactWriter w) (.beginValue src) := by
  cases src with
  | json =>
    cases fs <;>
      simp [compactWriter, compactBody, emit, Writer.step, Ledger.set, Prod.map,
        Cursor.run, String.foldl_eq_foldl_toList]
  | field k ty =>
    simp only [compactWriter, compactBody, emit, Writer.step, Ledger.set, Prod.map,
      enter_key, contains_members, empty_members, track_empty, id_eq]

theorem writer_refines (ts : Tools) :
    Kaze.Rule.Refines (emit ts) (Writer.step ts) compactWriter := by
  rintro ⟨past, _ | ⟨n, ix, body⟩, b⟩ x
  · cases x <;> first | rfl | rename_i src; cases src <;> rfl
  cases body with
  | fields fs =>
    cases x with
    | beginValue src => exact fields_refine ..
    | endCall =>
      simp [compactWriter, compactBody, emit, Writer.step, Ledger.close, Prod.map,
        Args.problem, members, Std.HashSet.isEmpty_ofList]
    | _ => rfl
  | field =>
    cases x <;> first | rfl | simp only [compactWriter, compactBody, emit, Writer.step,
      Ledger.set, Prod.map, id_eq, check_append, track_more, checked, recognized]
  | raw =>
    cases x <;> first | rfl | simp [compactWriter, compactBody, emit, Writer.step,
      Ledger.set, Prod.map, Cursor.run_append]
  | afterRaw =>
    cases x <;> first | rfl | simp [compactWriter, compactBody, emit, Writer.step,
      Ledger.close, Prod.map]

theorem write_word (ts : Tools) (xs : List Item) :
    Prod.map compactWriter id (Kaze.Rule.trace (emit ts) {} xs) =
      Kaze.Rule.trace (Writer.step ts) Writer.start xs :=
  (writer_refines ts).trace_eq {} xs

end Kimi.Spec
