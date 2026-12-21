import Kimi.Parser
import Glimmer.Proof.JsonText

/-! The transport is free to coalesce only adjacent pieces of the same
run. The normalized log still observes every character and every boundary. -/
namespace Kimi
open Kaze
variable {A : Type}

def Compatible (k : Sink A Event) : Prop :=
  ∀ a r s t, k (k a (Run.event r s)) (r.event t) = k a (r.event (s ++ t))

private theorem record_append (c : Call) (i : Nat) (b : Bool) (s t : String) :
    (c.record (.data i b s)).record (.data i b t) = c.record (.data i b (s ++ t)) := by
  cases e : c.closed <;> cases b <;>
    simp [Call.record, e, Event.arguments, Glimmer.JsonText.escape_append, String.append_assoc]

private theorem modify_append (cs : Array Call) (i : Nat) (b : Bool) (s t : String) :
    (cs.modify i (·.record (.data i b s))).modify i (·.record (.data i b t)) =
      cs.modify i (·.record (.data i b (s ++ t))) := by
  apply Array.ext_getElem?
  intro j
  by_cases e : i = j
  · subst j
    cases h : cs[i]? <;> simp [Array.getElem?_modify, h, record_append]
  · simp [Array.getElem?_modify, e]

theorem Output.compatible : Compatible add := by
  intro o r s t
  cases r with
  | text ch => cases ch <;> simp [Run.event, add, String.append_assoc]
  | data i b => simp [Run.event, add, modify_append]

def Event.atoms : Event → List Event
  | .text ch s => s.toList.map (fun c => .text ch (String.singleton c))
  | .data i b s => s.toList.map (fun c => .data i b (String.singleton c))
  | e => [e]

def Event.log (xs : List Event) (e : Event) := xs ++ e.atoms

theorem Event.compatible : Compatible log := by
  intro a r s t
  cases r <;> simp [log, Run.event, atoms, List.append_assoc]

@[simp] theorem Event.log_eq (es acc : List Event) :
    es.foldl Event.log acc = acc ++ es.flatMap Event.atoms := by
  induction es generalizing acc with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih]; simp [log]

namespace Batch

private theorem extend_twice (b : Batch) (r : Run) (s t : String) :
    (b.extend r s).extend r t = b.extend r (s ++ t) := by
  rcases b with ⟨es, _ | ⟨p,w⟩⟩
  · simp [extend]
  · by_cases h : p = r <;> simp [extend, h, String.append_assoc]

theorem compatible : Compatible add := by
  intro b r s t
  cases r with
  | text ch => exact extend_twice b (.text ch) _ _
  | data i q => exact extend_twice b (.data i q) _ _

theorem fold_extend (k : Sink A Event) (h : Compatible k) (a : A) (b : Batch)
    (r : Run) (s : String) :
    (b.extend r s).flush.foldl k a = k (b.flush.foldl k a) (r.event s) := by
  rcases b with ⟨es, _ | ⟨p,t⟩⟩
  · simp [extend, flush]
  · by_cases hp : p = r <;> simp [extend, flush, hp, h _ r t s]

theorem fold_add (k : Sink A Event) (h : Compatible k) (a : A) (b : Batch) (e : Event) :
    (b.add e).flush.foldl k a = k (b.flush.foldl k a) e := by
  cases e with
  | text ch s => exact fold_extend k h a b (.text ch) s
  | data i q s => exact fold_extend k h a b (.data i q) s
  | _ => simp [add, flush]

theorem preserves (k : Sink A Event) (h : Compatible k) (a : A) (es : List Event) :
    (es.foldl add {}).flush.foldl k a = es.foldl k a := by
  suffices ∀ b, (es.foldl add b).flush.foldl k a = es.foldl k (b.flush.foldl k a) from this {}
  intro b
  induction es generalizing b with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, fold_add k h, List.foldl_cons]

end Batch
end Kimi
