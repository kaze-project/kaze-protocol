import Glm53.Output
import Glimmer.Proof.JsonText

/-! A client can group adjacent packets of the same kind. The normalized
log retains the channel, call index, data mode and all structural events. -/
namespace Glm53
open Kaze
variable {A : Type}

def Compatible (k : Sink A Event) : Prop :=
  ∀ a r s t, k (k a (Run.event r s)) (r.event t) = k a (r.event (s ++ t))

private theorem data_append (c : Call) (i : Nat) (d : Delivery) (s t : String) :
    (c.add (.data i d s)).add (.data i d t) = c.add (.data i d (s ++ t)) := by
  cases he : c.complete <;> cases d <;>
    simp [Call.add, he, Event.arguments, Glimmer.JsonText.escape_append, String.append_assoc]
  all_goals cases c.preview <;> simp [String.append_assoc]

private theorem modify_data (xs : Array Call) (i : Nat) (d : Delivery) (s t : String) :
    (xs.modify i (·.add (.data i d s))).modify i (·.add (.data i d t)) =
      xs.modify i (·.add (.data i d (s ++ t))) := by
  apply Array.ext_getElem?
  intro j
  by_cases e : i = j
  · subst j
    cases h : xs[i]? <;> simp [Array.getElem?_modify, h, data_append]
  · simp [Array.getElem?_modify, e]

theorem Output.compatible : Compatible add := by
  intro o r s t
  cases r with
  | text ch => cases ch <;> simp [Run.event, add, String.append_assoc]
  | data i d => simp [Run.event, add, modify_data]

def Event.atoms : Event → List Event
  | .text ch s => s.toList.map (fun c => .text ch (String.singleton c))
  | .data i d s => s.toList.map (fun c => .data i d (String.singleton c))
  | e => [e]

def Event.log (xs : List Event) (e : Event) := xs ++ e.atoms

theorem Event.compatible : Compatible log := by
  intro a r x y
  cases r <;> simp [log, Run.event, atoms, List.append_assoc]

@[simp] theorem Event.log_eq (es acc : List Event) :
    es.foldl Event.log acc = acc ++ es.flatMap Event.atoms := by
  induction es generalizing acc with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih]; simp [log]

namespace Batch

@[simp] theorem add_run (b : Batch) (r : Run) (s : String) :
    b.add (r.event s) = b.extend r s := by cases r <;> rfl

theorem compatible : Compatible add := by
  rintro ⟨es, _|⟨p,v⟩⟩ r s t
  · simp [extend]
  · by_cases e : p = r <;> simp [extend, e, String.append_assoc]

theorem fold_extend (k : Sink A Event) (h : Compatible k) (a : A) (b : Batch)
    (r : Run) (s : String) :
    (b.extend r s).flush.foldl k a = k (b.flush.foldl k a) (r.event s) := by
  rcases b with ⟨es, _|⟨p,v⟩⟩
  · simp [extend, flush]
  · by_cases e : p = r <;> simp [extend, flush, e, h _ r v s]

theorem fold_add (k : Sink A Event) (h : Compatible k) (a : A) (b : Batch) (e : Event) :
    (b.add e).flush.foldl k a = k (b.flush.foldl k a) e := by
  cases e with
  | text ch s => exact fold_extend k h a b (.text ch) s
  | data i m s => exact fold_extend k h a b (.data i m) s
  | _ => simp [add, flush]

theorem preserves (k : Sink A Event) (h : Compatible k) (a : A) (es : List Event) :
    (es.foldl add {}).flush.foldl k a = es.foldl k a := by
  suffices ∀ b, (es.foldl add b).flush.foldl k a = es.foldl k (b.flush.foldl k a) from this {}
  intro b
  induction es generalizing b with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, fold_add k h, List.foldl_cons]

end Batch
end Glm53
