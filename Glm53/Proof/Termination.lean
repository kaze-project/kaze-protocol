import Glm53.Proof.Streaming

namespace Glm53.Parser
open Kaze
variable {A : Type}

theorem finishWith_terminal (p : Parser) (k : Sink A Event) (a : A) (e : End) :
    (p.finishWith k a e).1.status.terminal = true := by
  obtain ⟨v,ts,u,⟨n,m,_|h⟩⟩ := p <;> rfl

theorem finish_terminal (p : Parser) (e : End) : (p.finish e).1.status.terminal = true :=
  finishWith_terminal p Batch.add {} e

theorem eos_terminal (p : Parser) (i : TokenId) (h : i = 154820 ∨ i = 154827 ∨ i = 154829) :
    (p.feed #[i]).1.status.terminal = true := by
  rcases h with rfl | rfl | rfl
  · exact finishWith_terminal p Batch.add {} .eos
  · exact finishWith_terminal p Batch.add {} .user
  · exact finishWith_terminal p Batch.add {} .observation

private theorem no_events (ts : Tools) (n : Nat) (m : Mode Context Field) (e : Halt) (xs : List Glyph) :
    Rule.trace (Machine.step ts) ⟨n,m,some e⟩ xs = (⟨n,m,some e⟩,[]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> exact ih

theorem stopped_wire (p : Parser) (h : p.status.terminal = true) (xs : List Octet) :
    (p.wire xs).1.status = p.status ∧ (p.wire xs).2 = [] := by
  obtain ⟨v,ts,u,⟨n,m,_|e⟩⟩ := p
  · contradiction
  · simp [status, wire, Mode.status, no_events]

theorem stopped_feed (p : Parser) (h : p.status.terminal = true) (xs : Array TokenId) :
    (p.feed xs).1.status = p.status ∧ (p.feed xs).2 = #[] := by
  have he := stopped_wire p h (Spec.expand p.vocab xs.toList)
  simp only [feed, feed_wire p _ Batch.compatible, he.1, he.2]
  exact ⟨trivial, rfl⟩

theorem stopped_finish (p : Parser) (h : p.status.terminal = true) (e : End) :
    (p.finish e).1.status = p.status ∧ (p.finish e).2 = #[] := by
  have he := stopped_wire p h [.ctrl (.finish e)]
  simp only [finish, finish_wire, he.1, he.2]
  exact ⟨trivial, rfl⟩

theorem stopped_deliver (p : Parser) (h : p.status.terminal = true)
    (chunks : List (Array TokenId)) (e : Option End) :
    (p.deliver chunks e).1.status = p.status ∧ (p.deliver chunks e).2 = #[] := by
  induction chunks generalizing p with
  | nil =>
    cases e with
    | none => exact ⟨rfl, rfl⟩
    | some r => exact stopped_finish p h r
  | cons x xs ih =>
    have f := stopped_feed p h x
    have t := ih (p.feed x).1 (by rw [f.1, h])
    simp [deliver, f.1, f.2, t.1, t.2]

theorem after_terminal (p : Parser) (xs ys : List (Array TokenId)) (e : Option End)
    (h : (p.collected xs none).status.terminal = true) :
    p.collected (xs ++ ys) e = p.collected xs none := by
  have stop := stopped_deliver (p.deliver xs none).1 h ys e
  simp only [collected, deliver_append, stop.1, stop.2, Array.append_empty]

end Glm53.Parser
