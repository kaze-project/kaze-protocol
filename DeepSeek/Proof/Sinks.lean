import DeepSeek.Batch
import DeepSeek.Result
import Glimmer.Proof.JsonText

namespace DeepSeek

private theorem record_data_append (c : Call) (i : Nat) (b : Encoding) (s t : String) :
    (c.record (.data i b s)).record (.data i b t) = c.record (.data i b (s ++ t)) := by
  cases he : c.closed <;> cases b <;>
    simp [Call.record, he, Event.arguments, Event.issues, Encoding.fragment, Glimmer.JsonText.escape_append, String.append_assoc]
  all_goals cases c.preview <;> simp [String.append_assoc]

private theorem update_data (xs : Array Call) (i : Nat) (b : Encoding) (s t : String) :
    (xs.modify i (·.record (.data i b s))).modify i (·.record (.data i b t)) =
      xs.modify i (·.record (.data i b (s ++ t))) := by
  apply Array.ext_getElem?
  intro j
  by_cases e : i = j
  · subst j
    cases h : xs[i]? <;> simp [Array.getElem?_modify, h, record_data_append]
  · simp [Array.getElem?_modify, e]

theorem Output.compatible : Compatible add := by
  intro o r s t
  cases r with
  | text ch => cases ch <;> simp [Run.event, add, String.append_assoc]
  | data i b => simp [Run.event, add, update_data]

theorem Batch.compatible : Compatible add := by
  intro b r s t
  have h : (b.extend r s).extend r t = b.extend r (s ++ t) := by
    obtain ⟨es,_|⟨p,u⟩⟩ := b
    · simp [extend]
    · by_cases e : p = r <;> simp [extend, e, String.append_assoc]
  cases r <;> exact h

end DeepSeek
