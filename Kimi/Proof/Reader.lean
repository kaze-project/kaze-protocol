import Kimi.Proof.Input
import Kimi.Reader
import Kimi.Spec.Reader

namespace Kimi
open Kaze

namespace Reader

def view : Reader → Spec.Scan
  | .body z h => .content z h.toList
  | .header z h m s => .delimiter z h.toList m s.toList
  | .done x => .stopped x

@[simp] theorem view_position (p : Reader) : p.view.position = p.position := by
  cases p <;> simp [view, Spec.Scan.position, position, String.length_toList]

@[simp] theorem view_terminal (p : Reader) : p.view.terminal = p.terminal := by
  cases p <;> rfl

private theorem view_fail (p : Reader) (f : Fault) (live : p.terminal = false) :
    Prod.map view id (fail p f) = Spec.stop p.view.position (some f) := by
  rw [view_position]
  cases p <;> first | rfl | contradiction

private theorem view_finish (p : Reader) (r : End) (n : Nat) :
    Prod.map view id (finish p r n) = Spec.endAt p.view.position r n := by
  rw [view_position]; rfl

private theorem view_span (z : Zone) (h s : String) :
    Prod.map view id (span z h s) = Spec.ordinary z h.toList s := by
  unfold span Spec.ordinary
  cases Grammar.route z <;> dsimp only <;> try rfl
  · simp [Prod.map, view]
  · split
    · rfl
    · exact view_fail (.body z h) _ rfl

private theorem view_delimiter (z : Zone) (h : String) (m : Mark) (s : String) :
    Prod.map view id (delimiter z h m s) = Spec.interpret z h.toList m s.toList := by
  simp only [delimiter, Spec.interpret, String.ofList_toList]
  cases Grammar.tag z h m s with
  | some p => cases p; rfl
  | none => exact view_fail (.header z h m s) _ rfl

theorem refines : Kaze.Rule.Refines step Spec.read view := by
  intro p x
  cases p with
  | done => rfl
  | header z h m s =>
    cases x with
    | ctrl c =>
      cases c <;> first | exact view_delimiter .. |
        exact view_fail (.header z h m s) _ rfl | exact view_finish (.header z h m s) _ _
    | text t => simp [step, view, Spec.read, Prod.map]
    | badUtf8 => exact view_fail (.header z h m s) _ rfl
    | shortUtf8 r n => exact view_finish (.header z h m s) r n
  | body z h =>
    cases z <;> cases x <;> try rename_i c; cases c
    all_goals simp only [step, view, Spec.read, view_span]
    all_goals first | rfl | simp [Prod.map, view, fail, finish, position, Spec.endAt,
      Spec.stop, Spec.Scan.position]

end Reader
end Kimi
