import DeepSeek.Proof.Termination
import DeepSeek.Proof.Shape

/-! A structural stop cannot certify an open invocation. Individual
argument diagnostics remain a separate condition. -/
namespace DeepSeek
namespace Spec
open Kaze

private def SoundExit : Scan → Prop
  | .done info => info.fault = none → info.reason.isSome = true ∧
      (info.zone = .content ∨ info.zone = .afterBlock) ∧ info.heldAtoms = 0 ∧ info.heldBytes = 0
  | _ => True

private theorem stop_ok (z : Zone) (w : Word) (n : Nat) (r : End) (bytes : Nat) :
    SoundExit (.done (Grammar.stop z w n r bytes).1) := by
  cases z <;> simp only [Grammar.stop]
  all_goals repeat' split
  all_goals simp_all [SoundExit]

private theorem good_span (k : Span) (xs : Word) (a : Atom) : SoundExit (extend k xs a).1 := by
  simp only [extend]
  split <;> trivial

private theorem good_step (s : Scan) (ok : SoundExit s) (g : Glyph) :
    SoundExit (read s g).1 := by
  cases s with
  | done => exact ok
  | thinking =>
    cases g with
    | atom a =>
      cases a with
      | char => trivial
      | marker m => cases m <;> trivial
    | finish => simp only [read, Prod.map]; exact stop_ok _ _ _ _ _
    | _ => simp [read, SoundExit, Grammar.error]
  | afterBlock =>
    cases g with
    | finish => simp only [read, Prod.map]; exact stop_ok _ _ _ _ _
    | _ => simp [read, SoundExit, Grammar.error]
  | tag e t =>
    cases g with
    | atom a =>
      rw [read]
      cases Grammar.tag e t a <;> simp [production, SoundExit, Grammar.error]
    | finish => simp only [read, Prod.map]; exact stop_ok _ _ _ _ _
    | _ => simp [read, SoundExit, Grammar.error]
  | history k xs =>
    cases g with
    | atom a =>
      cases k <;> cases a with
      | char => exact good_span ..
      | marker m => cases m <;> first | exact good_span .. | simp [read, SoundExit, Grammar.error]
    | finish => simp only [read, Prod.map]; exact stop_ok _ _ _ _ _
    | _ => simp [read, SoundExit, Grammar.error]

private theorem good_word (s : Scan) (ok : SoundExit s) (gs : List Glyph) :
    SoundExit (Rule.trace read s gs).1 := by
  induction gs generalizing s with
  | nil => exact ok
  | cons x xs ih => exact ih _ (good_step _ ok x)

theorem end_shape (v : Vocab) (ts : Tools) (m : Mode) (ids : List TokenId) (e : Option End) :
    let s := (run v ts m ids e).status
    s.terminal = true → s.fault = none → s.reason.isSome = true ∧
      (s.zone = .content ∨ s.zone = .afterBlock) ∧ s.heldAtoms = 0 ∧ s.heldBytes = 0 := by
  have ok : SoundExit (run v ts m ids e).scan :=
    good_word (start m) (by cases m <;> trivial)
      (Rule.trace utf8 [] (expand v ids ++ terminate e)).2
  simp only [Derivation.status]
  cases h : (run v ts m ids e).scan with
  | done => rw [h] at ok; exact fun _ => ok
  | _ => simp [Scan.terminal]

end Spec

structure Result.Finished (y : Result) : Prop where
  reason : y.status.reason.isSome = true
  zone : y.status.zone = .content ∨ y.status.zone = .afterBlock
  noAtoms : y.status.heldAtoms = 0
  noBytes : y.status.heldBytes = 0
  idle : y.status.current = none
  closed : y.output.calls.size = y.status.closed
  sealedCount : y.output.sealedCount = y.output.calls.size
  frozen : ∀ i c, y.output.calls[i]? = some c → c.closed = true ∧ y.output.blockClosed i = true

namespace Parser

/-- A fault-free terminal result has no structurally unfinished data.
Values may still fail JSON, tool registration or parameter checks. -/
theorem finished (v : Vocab) (ts : Tools) (m : Mode) (xs : List (Array TokenId)) (e : Option End)
    (stop : ((new v ts m).collected xs e).status.terminal = true)
    (ok : ((new v ts m).collected xs e).status.fault = none) :
    ((new v ts m).collected xs e).Finished := by
  let y := (new v ts m).collected xs e
  have endShape : y.status.reason.isSome = true ∧
      (y.status.zone = .content ∨ y.status.zone = .afterBlock) ∧ y.status.heldAtoms = 0 ∧
      y.status.heldBytes = 0 := by
    unfold y
    rw [collected_correct] at stop ok ⊢
    exact Spec.end_shape v ts m (flatten xs) e stop ok
  obtain ⟨reason,zone,atoms,bytes⟩ := endShape
  have coh : y.Coherent := coherent v ts m xs e
  have curr : y.status.current = none := by
    rw [coh.current]; rcases zone with h|h <;> rw [h]
  have count := counts_exact v ts m xs e
  have eq : y.output.calls.size = y.status.closed := by
    have n := count.1
    change y.output.calls.size = y.status.closed + (if y.status.current.isSome then 1 else 0) at n
    simpa [curr] using n
  have total : y.output.sealedCount = y.output.calls.size := by
    rw [coh.sealedCount]
    rcases zone with h|h
    · rw [Status.blockClosed, h, coh.before h]; rfl
    · rw [Status.blockClosed, h, eq]; rfl
  refine ⟨reason,zone,atoms,bytes,curr,eq,total,?_⟩
  intro i c hi
  have lt : i < y.output.calls.size := (Array.getElem?_eq_some_iff.mp hi).choose
  exact ⟨((count.2 i c hi).2).mpr (eq ▸ lt), decide_eq_true (total ▸ lt)⟩

theorem terminal_irrevocable (v : Vocab) (ts : Tools) (m : Mode)
    (xs ys : List (Array TokenId)) (h : flatten xs <+: flatten ys) (e : Option End)
    (stop : ((new v ts m).collected xs none).status.terminal = true) :
    (new v ts m).collected ys e = (new v ts m).collected xs none := by
  obtain ⟨more,he⟩ := h
  have eq : flatten ys = flatten (xs ++ [more.toArray]) := by
    simpa [flatten] using he.symm
  rw [(chunk_invariant v ts m ys _ e eq).1, after_terminal _ _ _ _ stop]

/-- Even the final per-call execution filter is preserved under arbitrary
continuation and rechunking once it passes. -/
theorem candidate_irrevocable (v : Vocab) (ts : Tools) (m : Mode)
    (xs ys : List (Array TokenId)) (h : flatten xs <+: flatten ys) (e : Option End) (i : Nat)
    (ready : ((new v ts m).collected xs none).candidate i = true) :
    ((new v ts m).collected ys e).candidate i = true := by
  have stop : ((new v ts m).collected xs none).status.terminal = true := by
    simp only [Result.candidate, Status.normalEnd, Bool.and_eq_true] at ready
    exact ready.1.1.1.1
  rw [terminal_irrevocable v ts m xs ys h e stop,ready]

end Parser
end DeepSeek
