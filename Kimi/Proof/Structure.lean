import Kimi.Spec.Structure
import Kimi.Proof.Complete

namespace Kimi.Spec

private theorem release_ok (ch : Channel) (s : String) :
    walk .outside (Grammar.release ch s) = some .outside := by
  unfold Grammar.release
  split <;> rfl

private theorem first_ok (mode : Mode) (held : String) (m : Mark) (s : String)
    (q : Zone) (es : List Item) (h : Grammar.first mode held m s = some (q, es)) :
    walk .outside es = some (stage q) ∧ q ≠ .start .auto := by
  cases m <;> simp only [Grammar.first] at h
  all_goals repeat' split at h
  all_goals first | contradiction | cases h; exact ⟨rfl, by simp⟩ | cases h; exact ⟨release_ok .., by simp⟩

theorem tag_ok (z : Zone) (held : String) (m : Mark) (s : String)
    (q : Zone) (es : List Item) (h : Grammar.tag z held m s = some (q, es)) :
    walk (stage z) es = some (stage q) ∧ q ≠ .start .auto := by
  cases z with
  | start mode => exact first_ok mode held m s q es h
  | tools b =>
    cases b <;> cases m <;> cases e : Tag.call? s <;> simp [Grammar.tag, e] at h
    all_goals first | rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, by simp⟩ | grind [walk, stage, move]
  | call f =>
    cases f <;> cases m <;> cases e : Tag.field? s <;>
      simp only [Grammar.tag, Grammar.nextField, e, Option.bind_eq_bind, Option.bind,
        pure] at h
    all_goals repeat' split at h
    all_goals first | contradiction | cases h; exact ⟨rfl, by simp⟩
  | _ =>
    cases m <;> simp only [Grammar.tag] at h
    all_goals repeat' split at h
    all_goals first | contradiction | cases h; exact ⟨rfl, by simp⟩

private theorem ordinary_ok (z : Zone) (h : List Char) (s : String) :
    let r := ordinary z h s
    walk (stage z) r.2 = some (stage r.1.position.zone) := by
  cases z with
  | start mode => cases mode <;> rfl
  | _ =>
    first | rfl | simp only [ordinary, Grammar.route]; split <;> rfl

private theorem interpret_ok (z : Zone) (held : List Char) (m : Mark) (cs : List Char) :
    let r := interpret z held m cs
    walk (stage z) r.2 = some (stage r.1.position.zone) := by
  simp only [interpret]
  split
  · exact (tag_ok _ _ _ _ _ _ (by assumption)).1
  · rfl

private theorem read_ok (a : Scan) (x : Part) :
    let r := read a x
    walk (stage a.position.zone) r.2 = some (stage r.1.position.zone) := by
  cases a with
  | stopped => rfl
  | delimiter z h m cs =>
    cases x with
    | ctrl c => cases c <;> first | rfl | exact interpret_ok z h m cs
    | _ => rfl
  | content z h =>
    cases z <;> cases x
    all_goals first | rfl | exact ordinary_ok _ _ _ | rename_i c; cases c <;> rfl

theorem walk_append (s : Stage) (xs ys : List Item) :
    walk s (xs ++ ys) = (walk s xs).bind (fun q => walk q ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, walk]
    cases move s x <;> first | rfl | exact ih _

theorem grammatical (a : Scan) (xs : List Part) :
    let r := Kaze.Rule.trace read a xs
    walk (stage a.position.zone) r.2 = some (stage r.1.position.zone) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [Kaze.Rule.trace, walk_append, read_ok, Option.bind_some, ih]

end Kimi.Spec

namespace Kimi.Spec

theorem emit_accounts (ts : Tools) (l : Ledger) (x : Item) (s : Stage)
    (h : move l.stage x = some s) :
    let next := (emit ts l x).1
    next.stage = s ∧ next.counts = l.counts.add x ∧
      next.items = l.items ++ structural x := by
  rcases l with ⟨past, _ | ⟨name, ix, body⟩, n⟩
  · cases x <;> simp [Ledger.stage, move] at h
    all_goals subst s
    all_goals simp [emit, Ledger.stage, Ledger.set, Ledger.items, Ledger.counts, Counts.add,
      structural, partialCall, Draft.items]
  cases body with
  | fields fs =>
    cases x with
    | beginValue src =>
      cases fs <;> cases src <;> simp [Ledger.stage, move] at h
      all_goals subst s
      all_goals simp [emit, Ledger.stage, Ledger.set, Ledger.items, Ledger.counts, Counts.add,
        structural, partialCall, Draft.items, dataChars, List.append_assoc]
    | _ =>
      all_goals cases fs <;> simp [Ledger.stage, move] at h
      all_goals subst s
      all_goals simp [emit, Ledger.stage, Ledger.close, Ledger.items, Ledger.counts, Counts.add,
        structural, invocation, Args.items, partialCall, Draft.items, List.append_assoc]
  | _ =>
    cases x <;> simp [Ledger.stage, move] at h
    all_goals subst s
    all_goals simp [emit, Ledger.stage, Ledger.close, Ledger.set, Ledger.items,
      Ledger.counts, Counts.add, structural, dataChars, invocation, Args.items, Field.items,
      partialCall, Draft.items, List.append_assoc]

theorem history_exact (ts : Tools) (l : Ledger) (xs : List Item) (s : Stage)
    (good : walk l.stage xs = some s) :
    let next := (Kaze.Rule.trace (emit ts) l xs).1
    next.stage = s ∧ next.counts = xs.foldl Counts.add l.counts ∧
      next.items = l.items ++ xs.flatMap structural := by
  induction xs generalizing l with
  | nil =>
    simp [walk] at good
    simp [good]
  | cons x xs ih =>
    rw [walk] at good
    cases step : move l.stage x with
    | none => simp [step] at good
    | some q =>
      have a := emit_accounts ts l x q step
      have rest := ih (emit ts l x).1 (by rw [a.1]; simpa [step] using good)
      simp only [Kaze.Rule.trace, rest.1, rest.2.1, rest.2.2, a.2.1, a.2.2,
        List.foldl_cons, List.flatMap_cons, List.append_assoc, and_self]

theorem structure_exact (v : Vocab) (ts : Tools) (m : Mode) (xs : List TokenId)
    (e : Option End) :
    let d := run v ts m xs e
    d.ledger.stage = stage d.scan.position.zone ∧
      d.ledger.counts = d.items.foldl Counts.add {} ∧
      d.ledger.items = d.items.flatMap structural := by
  let parts := (Kaze.Rule.trace utf8 [] (expand v xs ++ terminate e)).2
  exact history_exact ts {} _ _ (grammatical (start m) parts)

end Kimi.Spec

namespace Kimi
open Spec

private theorem seal_le (xs : List Item) (t : Counts) (h : t.sealedCount ≤ t.closes) :
    (xs.foldl Counts.add t).sealedCount ≤ (xs.foldl Counts.add t).closes := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    cases x <;> simp [Counts.add, h, Nat.le_succ_of_le h]

theorem Parser.counts_exact (v : Vocab) (ts : Tools) (m : Mode)
    (xs : List (Array TokenId)) (e : Option End) :
    let counts := (Spec.run v ts m (flatten xs) e).items.foldl Counts.add {}
    let r := (new v ts m).collected xs e
    r.output.calls.size = counts.starts ∧ r.status.closed = counts.closes ∧
    r.output.sealedCount = counts.sealedCount ∧ counts.sealedCount ≤ counts.closes ∧
    (counts.starts = counts.closes ∧ r.status.current = none ∨
     counts.starts = counts.closes + 1 ∧ r.status.current = some counts.closes) := by
  have h := structure_exact v ts m (flatten xs) e
  have b := seal_le (Spec.run v ts m (flatten xs) e).items {} (Nat.le_refl 0)
  dsimp only at h ⊢
  rw [← h.2.1] at b ⊢
  rw [collected_correct]
  simp only [Spec.Derivation.result, Ledger.publish, Ledger.slots_length,
    Spec.Derivation.status, Ledger.counts] at b ⊢
  cases (Spec.run v ts m (flatten xs) e).ledger.active <;> simp [b]

/-- A successful slot has an actual invocation witness in the call word,
including the matching close. A later malformed suffix cannot invent it. -/
theorem Parser.complete_sound (v : Vocab) (ts : Tools) (m : Mode) (xs : List (Array TokenId))
    (e : Option End) (i : Nat) (c : Call)
    (slot : ((new v ts m).collected xs e).output.calls[i]? = some c) (ok : c.complete = true) :
    let d := Spec.run v ts m (flatten xs) e
    ∃ (pre : List (Invocation Args)) (a : Invocation Args) (post : List Item),
      pre.length = i ∧ c = closedCall ts i a ∧ a.body.Valid ∧
      d.items.flatMap structural = pre.flatMap invocation ++ invocation a ++ post := by
  let d := Spec.run v ts m (flatten xs) e
  obtain ⟨a, h, eq, valid⟩ := (complete_iff v ts m xs e i c).mp ⟨slot, ok⟩
  change d.ledger.past[i]? = some a at h
  let pre := d.ledger.past.take i
  let post := d.ledger.past.drop (i+1)
  obtain ⟨lt, val⟩ := List.getElem?_eq_some_iff.mp h
  have len : pre.length = i := by simp [pre, Nat.le_of_lt lt]
  have dec : d.ledger.past = pre ++ a :: post := by
    have he := List.take_append_drop i d.ledger.past
    rw [List.drop_eq_getElem_cons lt, val] at he
    exact he.symm
  refine ⟨pre, a, post.flatMap invocation ++ d.ledger.active.toList.flatMap partialCall,
    len, eq, valid, ?_⟩
  have hist : d.ledger.items = d.items.flatMap structural :=
    (structure_exact v ts m (flatten xs) e).2.2
  change d.items.flatMap structural = _
  rw [← hist, Ledger.items, dec]
  simp [List.flatMap_append, List.append_assoc]

end Kimi
