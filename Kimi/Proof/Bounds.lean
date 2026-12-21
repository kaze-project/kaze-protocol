import Kimi.Proof.Structure
import Kimi.Proof.Termination

/-!
Bounds on pending input. There is no global bound on the length of an
attribute or an ambiguous initial span. In a known mode, unresolved text
is always empty, and the byte decoder can buffer at most three bytes.
-/
namespace Kimi

open Glimmer (Utf8)
open Kaze.Rule (trace)

private def Small : Part → Prop
  | .shortUtf8 _ n => n ≤ 3
  | _ => True

private theorem small_trace (u : Utf8) (xs : List Octet) :
    ∀ x ∈ (trace Decode.step u xs).2, Small x := by
  induction xs generalizing u with
  | nil => simp [trace]
  | cons b xs ih =>
    simp only [trace, List.mem_append, or_imp, forall_and]
    refine ⟨?_, ih _⟩
    cases b with
    | byte c =>
      intro x h
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp h
      cases g <;> trivial
    | ctrl c =>
      simp only [Decode.step, List.mem_singleton, forall_eq]
      cases c <;> cases u <;> simp [Small, Decode.boundary, Utf8.size]

namespace Spec

private def Bound (m : Mode) (a : Scan) : Prop :=
  a.position.heldBytes ≤ 3 ∧
    (m ≠ .auto → a.position.unresolved = 0 ∧ a.position.zone ≠ .start .auto)

private theorem ordinary_bound (m : Mode) (z : Zone) (p : List Char) (s : String)
    (h : Bound m (.content z p)) : Bound m (ordinary z p s).1 := by
  cases z with
  | start mode =>
    cases mode <;> simp [Bound, ordinary, Grammar.route, Scan.position] at h ⊢
    all_goals grind
  | _ =>
    simp only [ordinary, Grammar.route]
    all_goals first | exact h | split <;> exact h

private theorem read_bound (m : Mode) (a : Scan) (x : Part)
    (h : Bound m a) (hx : Small x) : Bound m (read a x).1 := by
  rw [read.eq_def]
  split
  all_goals first | exact h | exact ordinary_bound _ _ _ _ h |
    exact ⟨hx, h.2⟩ | exact ⟨Nat.zero_le 3, h.2⟩ | skip
  unfold interpret
  split
  · rename_i he
    have hn := (tag_ok _ _ _ _ _ _ he).2
    exact ⟨Nat.zero_le 3, fun _ => ⟨rfl, hn⟩⟩
  · exact ⟨Nat.zero_le 3, h.2⟩

private theorem trace_bound (m : Mode) (a : Scan) (xs : List Part)
    (h : Bound m a) (hx : ∀ x ∈ xs, Small x) : Bound m (trace read a xs).1 := by
  induction xs generalizing a with
  | nil => exact h
  | cons x xs ih =>
    have ht := List.forall_mem_cons.mp hx
    exact ih _ (read_bound m a x h ht.1) ht.2

theorem derive_bound (ts : Tools) (m : Mode) (xs : List Octet) :
    let s := (derive ts m xs).status
    s.heldBytes ≤ 3 ∧ (m ≠ .auto → s.unresolved = 0) := by
  have he := Decode.refines.trace_eq .ready xs
  change Prod.map Utf8.pending id _ = trace utf8 [] _ at he
  have h0 : Bound m (start m) := ⟨Nat.zero_le 3, fun hn => ⟨rfl, by
    simp [start, Scan.position, hn]⟩⟩
  have hd := trace_bound m _ _ h0 (small_trace .ready xs)
  simp only [Derivation.status, derive, ← he, Prod.map, id_eq]
  refine ⟨?_, fun hn => (hd.2 hn).1⟩
  split
  · exact hd.1
  · cases (trace Decode.step .ready xs).1 <;> simp [Utf8.pending]

end Spec

namespace Parser

theorem lookahead_bound (v : Vocab) (ts : Tools) (m : Mode) (chunks : List (Array TokenId))
    (e : Option End) :
    let s := ((new v ts m).deliver chunks e).1.status
    s.heldBytes ≤ 3 ∧ (m ≠ .auto → s.unresolved = 0) := by
  dsimp only
  rw [(deliver_correct v ts m chunks e).1]
  exact Spec.derive_bound ts m _

/-- Compare any two cutoff points, allowing unrelated end reasons as well
as live prefixes. Even invalid but closed calls are frozen. -/
theorem cutoffs_stable (v : Vocab) (ts : Tools) (m : Mode)
    (xs ys : List (Array TokenId)) (h : flatten xs <+: flatten ys) (early late : Option End) :
    ((new v ts m).collected xs early).output.Stable
      ((new v ts m).collected ys late).output ∧
    ((new v ts m).deliver xs early).2.toList.flatMap Event.atoms <+:
      ((new v ts m).deliver ys late).2.toList.flatMap Event.atoms := by
  have ho := output_irrevocable v ts m xs ys h late
  have he := events_irrevocable v ts m xs ys h late
  cases early with
  | none => exact ⟨ho, he⟩
  | some r =>
    rw [end_output, (deliver_end _ xs r).2]
    exact ⟨ho, he⟩

end Parser
end Kimi
