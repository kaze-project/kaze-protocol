import Glimmer.Proof.Streaming

namespace Glimmer
open Kaze

theorem Reader.finish_halts (r : Reader) (e : End) (n : Nat) :
    (r.step (.ctrl (.finish e))).1.terminal.isSome = true ∧
    (r.step (.shortUtf8 e n)).1.terminal.isSome = true := by
  cases r with
  | done => exact ⟨rfl, rfl⟩
  | header o s =>
    simp only [step, Grammar.control, position, pending, Grammar.finish]
    by_cases h : (o == .initial && !s.isEmpty && !Grammar.looksLikeHeader s) = true <;>
      by_cases h' : (o == .explicitStart || !s.isEmpty) = true <;> simp only [h, h', ↓reduceIte]
    all_goals exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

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
  cases h : p.utf with
  | ready => exact (Reader.finish_halts p.reader e 0).1
  | one => exact (Reader.finish_halts p.reader e 1).2
  | two => exact (Reader.finish_halts p.reader e 2).2
  | three => exact (Reader.finish_halts p.reader e 3).2

theorem finish_terminal (p : Parser) (e : End) : (p.finish e).1.status.terminal = true :=
  finishWith_terminal p Batch.add {} e

theorem eos_terminal (p : Parser) (id : Nat) (h : id = 200008 ∨ id = 200001) :
    (p.feed #[id]).1.status.terminal = true := by
  rcases h with h | h
  · subst id
    exact finishWith_terminal p Batch.add {} .eot
  · subst id
    exact finishWith_terminal p Batch.add {} .eos

theorem stopped_wire (p : Parser) (h : p.status.terminal = true) (xs : List Octet) :
    (p.wire xs).1.status = p.status ∧ (p.wire xs).2 = [] := by
  simp only [status] at h
  cases he : p.reader with
  | done info =>
    simp [status, wire, he, Reader.trace_done, Reader.terminal, Reader.position]
  | _ => simp [he, Reader.terminal] at h

theorem stopped_feed (p : Parser) (h : p.status.terminal = true) (xs : Array TokenId) :
    (p.feed xs).1.status = p.status ∧ (p.feed xs).2 = #[] := by
  have he := stopped_wire p h (Spec.expand p.vocab xs.toList)
  simp only [feed, feed_wire, he.1, he.2]
  exact ⟨trivial, rfl⟩

theorem stopped_finish (p : Parser) (h : p.status.terminal = true) (e : End) :
    (p.finish e).1.status = p.status ∧ (p.finish e).2 = #[] := by
  have he := stopped_wire p h [.ctrl (.finish e)]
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
end Glimmer

namespace Glimmer.Parser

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

end Glimmer.Parser
