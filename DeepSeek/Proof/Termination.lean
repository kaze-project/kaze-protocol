import DeepSeek.Proof.Streaming

namespace DeepSeek
open Kaze

theorem Reader.finish_halts (s : Reader) (r : End) (n : Nat) :
    (s.step (.finish r n)).1.terminal.isSome = true := by
  cases s <;> rfl

theorem Reader.trace_done (i : Exit) (xs : List Glyph) :
    Rule.trace Reader.step (.done i) xs = (.done i, []) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Rule.trace, Reader.step, ih]

namespace Parser
variable {A : Type}

theorem finishWith_terminal (p : Parser) (k : Sink A Event) (a : A) (e : End) :
    (p.finishWith k a e).1.status.terminal = true := by
  simp only [finishWith, pipeline, pack, unpack, Rule.push, status]
  exact Reader.finish_halts p.reader e p.utf.size

theorem finish_terminal (p : Parser) (e : End) : (p.finish e).1.status.terminal = true :=
  finishWith_terminal p Batch.add {} e

theorem eos_terminal (p : Parser) : (p.feed #[1]).1.status.terminal = true := by
  rw [feed, feedRuns_eq _ _ Batch.compatible, feedWith, fastPipeline_eq]
  exact finishWith_terminal p Batch.add {} .eos

theorem stopped_wire (p : Parser) (h : p.status.terminal = true) (xs : List Octet) :
    (p.wire xs).1.status = p.status ∧ (p.wire xs).2 = [] := by
  simp only [status] at h
  cases he : p.reader with
  | done info =>
    simp [status, wire, he, Reader.trace_done, Reader.terminal, Reader.position, Reader.size]
  | _ => simp [he, Reader.terminal] at h

theorem stopped_feed (p : Parser) (h : p.status.terminal = true) (xs : Array TokenId) :
    (p.feed xs).1.status = p.status ∧ (p.feed xs).2 = #[] := by
  have he := stopped_wire p h (Spec.expand p.vocab xs.toList)
  simp only [feed, feedRuns_eq _ _ Batch.compatible, feed_wire, he.1, he.2]
  exact ⟨trivial, rfl⟩

theorem stopped_finish (p : Parser) (h : p.status.terminal = true) (e : End) :
    (p.finish e).1.status = p.status ∧ (p.finish e).2 = #[] := by
  have he := stopped_wire p h [.finish e]
  simp only [finish, finish_wire, he.1, he.2]
  exact ⟨trivial, rfl⟩

theorem stopped_deliver (p : Parser) (h : p.status.terminal = true)
    (chunks : List (Array TokenId)) (end? : Option End) :
    (p.deliver chunks end?).1.status = p.status ∧ (p.deliver chunks end?).2 = #[] := by
  induction chunks generalizing p with
  | nil =>
    cases end? with
    | none => exact ⟨rfl, rfl⟩
    | some e => exact stopped_finish p h e
  | cons x xs ih =>
    have f := stopped_feed p h x
    have t := ih (p.feed x).1 (by rw [f.1, h])
    simp [deliver, f.1, f.2, t.1, t.2]

end Parser
end DeepSeek

namespace DeepSeek.Parser

theorem deliver_append (p : Parser) (xs ys : List (Array TokenId)) (e : Option End) :
    p.deliver (xs ++ ys) e =
      let a := p.deliver xs none
      let b := a.1.deliver ys e
      (b.1, a.2 ++ b.2) := by
  induction xs generalizing p with
  | nil => simp [deliver]
  | cons x xs ih => simp only [List.cons_append, deliver, ih, Array.append_assoc]

/-- A terminal observation includes every deliverable part of the result.
A transport may feed an arbitrary later suffix, with or without a finish. -/
theorem after_terminal (p : Parser) (xs ys : List (Array TokenId)) (e : Option End)
    (h : (p.collected xs none).status.terminal = true) :
    p.collected (xs ++ ys) e = p.collected xs none := by
  have stop := stopped_deliver (p.deliver xs none).1 h ys e
  simp only [collected, deliver_append, stop.1, stop.2, Array.append_empty]

end DeepSeek.Parser
