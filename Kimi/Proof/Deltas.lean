import Kimi.Proof.Bounds

/-!
A client that keeps no Output can filter a public event stream by index
and concatenate the argument fragments directly. There is exactly one
name per slot and exactly one outcome per closed call.
-/
namespace Kimi

def Event.declaration (i : Nat) : Event → Option CallInfo
  | .start j info => if j = i then some info else none
  | _ => none

def Event.outcome (i : Nat) : Event → Option (Option Problem)
  | .close j _ problem => if j = i then some problem else none
  | _ => none

def Event.fragments (i : Nat) (es : List Event) : String :=
  String.join (es.map (Event.argumentAt i))

structure Deltas where
  names : List CallInfo := []
  arguments : String := ""
  outcomes : List (Option Problem) := []

namespace Deltas

def view (i : Nat) (es : List Event) : Deltas :=
  ⟨es.filterMap (Event.declaration i), Event.fragments i es, es.filterMap (Event.outcome i)⟩

def slot (o : Output) (i : Nat) : Deltas :=
  match o.calls[i]? with
  | none => {}
  | some c => ⟨[c.info], c.arguments, if c.closed then [c.problem] else []⟩

def join (a b : Deltas) : Deltas :=
  ⟨a.names ++ b.names, a.arguments ++ b.arguments, a.outcomes ++ b.outcomes⟩

def record (i : Nat) (a : Deltas) (e : Event) : Deltas := a.join (view i [e])

@[simp] theorem join_empty (a : Deltas) : a.join {} = a := by simp [join]
@[simp] theorem empty_join (a : Deltas) : join {} a = a := by simp [join]
@[simp] theorem view_empty (i : Nat) : view i [] = {} := by simp [view, Event.fragments]
theorem assoc (a b c : Deltas) : (a.join b).join c = a.join (b.join c) := by
  simp [join, String.append_assoc]

theorem view_append (i : Nat) (xs ys : List Event) :
    view i (xs ++ ys) = (view i xs).join (view i ys) := by
  simp [view, Event.fragments, join]

theorem fold (i : Nat) (a : Deltas) (es : List Event) :
    es.foldl (record i) a = a.join (view i es) := by
  induction es generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, record, assoc, ← view_append, List.singleton_append]

theorem compatible (i : Nat) : Compatible (record i) := by
  intro a r s t
  cases r with
  | text => simp [record, join, view, List.filterMap, Event.fragments, Event.declaration, Event.outcome,
      Event.argumentAt, Event.arguments, Run.event]
  | data j b =>
    cases b <;> by_cases h : j = i <;>
      simp [record, join, view, List.filterMap, Event.fragments, Event.declaration, Event.outcome,
        Event.argumentAt, Event.arguments, Event.index?, Run.event, h,
        Glimmer.JsonText.escape_append, String.append_assoc]

def Fits (o : Output) : Event → Prop
  | .text .. | .seal .. => True
  | .start j _ => o.calls.size = j
  | .beginValue j .. | .data j .. | .endValue j .. =>
    ∃ c, o.calls[j]? = some c ∧ c.closed = false
  | .close j _ p => ∃ c, o.calls[j]? = some c ∧ c.closed = false ∧ c.problem = p

theorem add (o : Output) (i : Nat) (e : Event) (h : Fits o e) :
    slot (o.add e) i = record i (slot o i) e := by
  cases e with
  | text ch s =>
    cases ch <;> simp [slot, record, view, List.filterMap, Event.fragments, Event.declaration,
      Event.outcome, Event.argumentAt, Event.index?, Output.add, join]
  | «seal» =>
    simp [slot, record, view, List.filterMap, Event.fragments, Event.declaration,
      Event.outcome, Event.argumentAt, Event.index?, Output.add, join]
  | start j info =>
    change o.calls.size = j at h
    subst j
    by_cases eq : i = o.calls.size
    · subst i
      simp [slot, Output.add, record, view, List.filterMap, Event.fragments, Event.declaration, Event.outcome,
        Event.argumentAt, Event.arguments, join]
    · simp [slot, Output.add, Array.getElem?_push, eq, Ne.symm eq, record, view, List.filterMap, Event.fragments,
        Event.declaration, Event.outcome, Event.argumentAt, Event.arguments, join]
  | beginValue j src a b | data j _ _ | endValue j _ _ | close j _ _ =>
    by_cases eq : j = i
    · subst j
      simp only [Fits] at h
      first | obtain ⟨c, hc, cl, hp⟩ := h | obtain ⟨c, hc, cl⟩ := h
      all_goals try subst_vars
      all_goals try cases src
      all_goals simp [slot, Output.add, Array.getElem?_modify, hc, cl, Call.record, record,
        view, List.filterMap, join, Event.fragments, Event.declaration, Event.outcome, Event.argumentAt,
        Event.index?]
    · simp [slot, Output.add, Array.getElem?_modify, eq, record, view, List.filterMap, Event.fragments,
        Event.declaration, Event.outcome, Event.argumentAt, Event.index?, join]

open Spec

private theorem shape (ts : Tools) (l : Ledger) (x : Item) (r c : String) :
    (emit ts l x).2 = [] ∨
      ∃ e, (emit ts l x).2 = [e] ∧ Fits (l.publish ts r c) e := by
  rcases l with ⟨past, _ | ⟨name, ix, (⟨_ | _⟩ | ⟨fs, k, ty, raw⟩ | ⟨raw⟩ | ⟨raw⟩)⟩, n⟩
  all_goals rcases x with ⟨ch, text⟩ | ⟨nm, idx⟩ | ⟨_ | _⟩ | ⟨s⟩ | _ | _ | _
  all_goals first | left; rfl | right; exact ⟨_, rfl, trivial⟩ | skip
  all_goals right; refine ⟨_, rfl, ?_⟩
  all_goals simp only [Fits, Ledger.publish, Ledger.slot_at]
  all_goals simp [Ledger.slots_length, openCall,
    Draft.problem, Args.problem]

private theorem word (ts : Tools) (l : Ledger) (r c : String) (xs : List Item) (i : Nat) :
    let y := Kaze.Rule.trace (emit ts) l xs
    slot (y.1.publish ts (r ++ projection .reasoning xs) (c ++ projection .response xs)) i =
      (slot (l.publish ts r c) i).join (view i y.2) := by
  induction xs generalizing l r c with
  | nil => simp [projection]
  | cons x xs ih =>
    have step : let t := emit ts l x
                slot (t.1.publish ts (afterText .reasoning r x) (afterText .response c x)) i =
                  (slot (l.publish ts r c) i).join (view i t.2) := by
      dsimp only
      rw [← publish_step]
      rcases shape ts l x r c with h | ⟨e, h, ok⟩
      · simp [h]
      · rw [h, List.foldl_cons, List.foldl_nil, add _ _ _ ok]; rfl
    have prepend (ch : Channel) :
        projection ch (x :: xs) = projection ch [x] ++ projection ch xs :=
      projection_append ch [x] xs
    simp only [Kaze.Rule.trace, prepend, ← String.append_assoc, view_append]
    simp only [afterText] at step
    rw [ih, step, assoc]

theorem exact_view (v : Vocab) (ts : Tools) (m : Mode) (ids : List TokenId)
    (e : Option End) (i : Nat) :
    let d := run v ts m ids e
    slot (d.result ts).output i = view i d.events := by
  let d := run v ts m ids e
  have h := word ts {} "" "" d.items i
  have empty : slot (({} : Ledger).publish ts "" "") i = {} := by
    simp [slot, Ledger.publish, Ledger.slots]
  simp only [String.empty_append, empty, empty_join] at h
  exact h

end Deltas

namespace Parser

/-- Exact client contract without using the collector. Filtering the
public events at an index yields a single declaration, all and only the
argument characters of that call, and one outcome iff closed. -/
theorem deltas_exact (v : Vocab) (ts : Tools) (m : Mode)
    (xs : List (Array TokenId)) (end? : Option End) (i : Nat) :
    let es := ((new v ts m).deliver xs end?).2.toList
    let o := ((new v ts m).collected xs end?).output
    Deltas.view i es = Deltas.slot o i := by
  have h := (replay_correct v ts m (Deltas.record i) (Deltas.compatible i) {} xs end?).2
  simp only [← Array.foldl_toList, Deltas.fold, Deltas.empty_join] at h
  dsimp only
  rw [collected_correct, Deltas.exact_view, h]

theorem slot_deltas (v : Vocab) (ts : Tools) (m : Mode)
    (xs : List (Array TokenId)) (end? : Option End) (i : Nat) (c : Call)
    (pos : ((new v ts m).collected xs end?).output.calls[i]? = some c) :
    let es := ((new v ts m).deliver xs end?).2.toList
    es.filterMap (Event.declaration i) = [c.info] ∧
    Event.fragments i es = c.arguments ∧
    es.filterMap (Event.outcome i) = (if c.closed then [c.problem] else []) := by
  have e := deltas_exact v ts m xs end? i
  simp only [Deltas.view, Deltas.slot, pos, Deltas.mk.injEq] at e
  exact e

/-- Directly concatenating deltas is monotone at every index, even
when the first trace ended before that index was created. -/
theorem arguments_prefix (v : Vocab) (ts : Tools) (m : Mode)
    (xs ys : List (Array TokenId)) (h : flatten xs <+: flatten ys)
    (early late : Option End) (i : Nat) :
    (Event.fragments i ((new v ts m).deliver xs early).2.toList).toList <+:
      (Event.fragments i ((new v ts m).deliver ys late).2.toList).toList := by
  have same (chunks : List (Array TokenId)) (e : Option End) :
      Event.fragments i ((new v ts m).deliver chunks e).2.toList =
        (Deltas.slot ((new v ts m).collected chunks e).output i).arguments :=
    congrArg Deltas.arguments (deltas_exact v ts m chunks e i)
  rw [same, same]
  have hs := (cutoffs_stable v ts m xs ys h early late).1
  cases hx : ((new v ts m).collected xs early).output.calls[i]? with
  | none => simp [Deltas.slot, hx]
  | some c =>
    obtain ⟨d, hy, good⟩ := hs.calls i c hx
    simpa only [Deltas.slot, hx, hy] using good.arguments

end Parser
end Kimi
