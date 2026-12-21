import Kimi.Proof.Streaming

namespace Kimi
open Kaze

theorem Reader.finish_halts (p : Reader) (r : End) (n : Nat) :
    let q := p.step (.ctrl (.finish r))
    let t := p.step (.shortUtf8 r n)
    (q.1.terminal = true ∧ q.2 = []) ∧ (t.1.terminal = true ∧ t.2 = []) := by
  cases p with
  | body z h => cases z <;> exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  | _ => exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem Reader.trace_done (i : Exit) (xs : List Part) :
    Kaze.Rule.trace Reader.step (.done i) xs = (.done i, []) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Kaze.Rule.trace, step, ih]

namespace Parser
variable {A : Type}

/-- No synthetic closing quotes, braces, tags, or calls at a cutoff. -/
theorem finishWith_exact (p : Parser) (k : Sink A Event) (a : A) (e : End) :
    let q := p.finishWith k a e
    q.1.status.terminal = true ∧ q.1.writer = p.writer ∧ q.2 = a := by
  have stop : let x := Reader.step p.reader (Decode.boundary p.utf (.finish e))
              x.1.terminal = true ∧ x.2 = [] := by
    cases p.utf with
    | ready => exact (Reader.finish_halts p.reader e 0).1
    | one => exact (Reader.finish_halts p.reader e 1).2
    | two => exact (Reader.finish_halts p.reader e 2).2
    | three => exact (Reader.finish_halts p.reader e 3).2
  simp only [finishWith, Decode.push, consume, Kaze.Rule.push, pack, unpack, Decode.step,
    status, List.foldl_cons, List.foldl_nil, stop.1, stop.2, and_self]

theorem finish_terminal (p : Parser) (e : End) : (p.finish e).1.status.terminal = true :=
  (finishWith_exact p Batch.add {} e).1

theorem finish_no_events (p : Parser) (e : End) : (p.finish e).2 = #[] := by
  simp only [finish, (finishWith_exact p Batch.add {} e).2.2]; rfl

theorem eos_terminal (p : Parser) (id : Nat) (h : id = 163586 ∨ id = 163585) :
    (p.feed #[id]).1.status.terminal = true ∧ (p.feed #[id]).2 = #[] := by
  rcases h with h | h
  · subst id
    exact ⟨finish_terminal p .eom, finish_no_events p .eom⟩
  · subst id
    exact ⟨finish_terminal p .eos, finish_no_events p .eos⟩

theorem stopped_wire (p : Parser) (h : p.status.terminal = true) (xs : List Octet) :
    (p.wire xs).1.status = p.status ∧ (p.wire xs).2 = [] := by
  simp only [status] at h
  cases he : p.reader with
  | done info => simp [status, wire, he, Reader.trace_done, Reader.terminal]
  | _ => simp [he, Reader.terminal] at h

theorem stopped_feed (p : Parser) (h : p.status.terminal = true) (xs : Array TokenId) :
    (p.feed xs).1.status = p.status ∧ (p.feed xs).2 = #[] := by
  have he := stopped_wire p h (Spec.expand p.vocab xs.toList)
  simp only [feed, feed_wire _ _ Batch.compatible, he.1, he.2]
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

theorem deliver_append (p : Parser) (xs ys : List (Array TokenId)) (e : Option End) :
    p.deliver (xs ++ ys) e =
      let a := p.deliver xs none
      let b := a.1.deliver ys e
      (b.1, a.2 ++ b.2) := by
  induction xs generalizing p with
  | nil => simp [deliver]
  | cons x xs ih => simp only [List.cons_append, deliver, ih, Array.append_assoc]

theorem after_terminal (p : Parser) (xs ys : List (Array TokenId)) (e : Option End)
    (h : (p.collected xs none).status.terminal = true) :
    p.collected (xs ++ ys) e = p.collected xs none := by
  have stop := stopped_deliver (p.deliver xs none).1 h ys e
  simp only [collected, deliver_append, stop.1, stop.2, Array.append_empty]

theorem deliver_end (p : Parser) (xs : List (Array TokenId)) (r : End) :
    (p.deliver xs (some r)).1.status.terminal = true ∧
    (p.deliver xs (some r)).2 = (p.deliver xs none).2 := by
  induction xs generalizing p with
  | nil => exact ⟨finish_terminal p r, finish_no_events p r⟩
  | cons x xs ih =>
    have e := ih (p.feed x).1
    simp [deliver, e.1, e.2]

/-- Comparing *different* cutoff points with external ends also preserves
all previously collected output. Their terminal statuses can of course differ. -/
theorem end_output (p : Parser) (xs : List (Array TokenId)) (r : End) :
    (p.collected xs (some r)).output = (p.collected xs none).output := by
  simp only [collected, (deliver_end p xs r).2]

end Parser
end Kimi
