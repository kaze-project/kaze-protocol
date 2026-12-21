import Glm53.Proof.Core

namespace Glm53
open Kaze

namespace Parser

/-- The actual array API, used repeatedly with a final optional finish.
A mathematical client stores the entire log. Production need not do so. -/
def deliver (p : Parser) (chunks : List (Array TokenId)) (e : Option End) :
    Parser × Array Event :=
  match chunks with
  | [] => match e with
    | none => (p, #[])
    | some r => p.finish r
  | xs :: more =>
    let q := p.feed xs
    let t := q.1.deliver more e
    (t.1, q.2 ++ t.2)

def collected (p : Parser) (chunks : List (Array TokenId)) (e : Option End) : Result :=
  let (q, es) := p.deliver chunks e
  ⟨Output.consume {} es, q.status⟩

theorem replay_deliver {A : Type} (p : Parser) (k : Sink A Event) (h : Compatible k) (a : A)
    (chunks : List (Array TokenId)) (e : Option End) :
    replay k a (p.deliver chunks e) =
      let q := p.foldChunks k a chunks
      q.1.optionalEnd k q.2 e := by
  induction chunks generalizing p a with
  | nil =>
    cases e with
    | none => rfl
    | some r => exact replay_finish p k h a r
  | cons xs more ih =>
    rw [deliver]
    simp only [replay, Array.foldl_append]
    change replay k (Array.foldl k a (p.feed xs).2) ((p.feed xs).1.deliver more e) = _
    rw [ih]
    simp only [foldChunks, List.foldl_cons, ← replay_feed p k h, replay]

/-- End-to-end online correctness for the implementation, including its
UTF-8 fast path and coalescer. All fields are observable in this theorem. -/
theorem deliver_correct (v : Vocab) (ts : Tools) (chunks : List (Array TokenId)) (e : Option End) :
    let q := (new v ts).deliver chunks e
    let d := Spec.run v ts (flatten chunks) e
    q.1.status = d.document.status d.pending.length ∧
    q.2.toList.flatMap Event.atoms = d.events.flatMap Event.atoms ∧
    Output.consume {} q.2 = d.document.output ts := by
  have ea := foldChunks_correct v ts Event.log Event.compatible [] chunks e
  have eo := foldChunks_correct v ts Output.add Output.compatible {} chunks e
  have ra := replay_deliver (new v ts) Event.log Event.compatible [] chunks e
  have ro := replay_deliver (new v ts) Output.add Output.compatible {} chunks e
  dsimp only at ea eo ra ro
  rw [← ra] at ea
  rw [← ro] at eo
  exact ⟨eo.1.status, by simpa [replay, ← Array.foldl_toList] using ea.2,
    eo.2.trans (Spec.run_projects ..)⟩

theorem collected_correct (v : Vocab) (ts : Tools) (chunks : List (Array TokenId)) (e : Option End) :
    (new v ts).collected chunks e = Spec.meaning v ts (flatten chunks) e := by
  have h := deliver_correct v ts chunks e
  simp only [collected, h.2.2, h.1, Spec.meaning, Spec.Document.result]

/-- Even the BPE segmentation and external versus retained stops may
vary when the resulting word of bytes and control symbols is the same. -/
theorem wire_invariant (v w : Vocab) (ts : Tools) (xs ys : List (Array TokenId))
    (e f : Option End)
    (eq : Spec.expand v (flatten xs) ++ Spec.ending e =
      Spec.expand w (flatten ys) ++ Spec.ending f) :
    (new v ts).collected xs e = (new w ts).collected ys f ∧
    ((new v ts).deliver xs e).2.toList.flatMap Event.atoms =
      ((new w ts).deliver ys f).2.toList.flatMap Event.atoms := by
  rw [collected_correct,collected_correct,(deliver_correct v ts xs e).2.1,
    (deliver_correct w ts ys f).2.1]
  simp only [Spec.meaning,Spec.run,eq,and_self]

/-- No assumptions about the chunks, the presence of a terminator, or
the validity of the token stream. Normalization only splits runs. -/
theorem chunk_invariant (v : Vocab) (ts : Tools) (xs ys : List (Array TokenId))
    (e : Option End) (eq : flatten xs = flatten ys) :
    (new v ts).collected xs e = (new v ts).collected ys e ∧
    ((new v ts).deliver xs e).2.toList.flatMap Event.atoms =
      ((new v ts).deliver ys e).2.toList.flatMap Event.atoms := by
  exact wire_invariant v v ts xs ys e e (by rw [eq])

theorem stream_eq_parse (v : Vocab) (ts : Tools) (chunks : List (Array TokenId)) (e : End) :
    (new v ts).collected chunks (some e) = parse v ts (flatten chunks).toArray e := by
  rw [collected_correct, parse_correct, List.toList_toArray]

theorem deliver_append (p : Parser) (xs ys : List (Array TokenId)) (e : Option End) :
    p.deliver (xs ++ ys) e =
      let a := p.deliver xs none
      let b := a.1.deliver ys e
      (b.1, a.2 ++ b.2) := by
  induction xs generalizing p with
  | nil => simp [deliver]
  | cons x xs ih => simp only [List.cons_append, deliver, ih, Array.append_assoc]

end Parser

theorem Spec.log_prefix (v : Vocab) (ts : Tools) {xs ys : List TokenId}
    (h : xs <+: ys) (e : Option End) :
    (run v ts xs none).events <+: (run v ts ys e).events := by
  obtain ⟨zs, rfl⟩ := h
  simp only [run, derive, expand, ending, List.append_nil, List.flatMap_append, List.append_assoc,
    Rule.trace_append unicode []]
  exact Rule.trace_prefix (read ts) {} _ _

/-- All text, raw data and structural events are irrevocable, even if the
longer execution would have used a completely different partition. -/
theorem Parser.events_irrevocable (v : Vocab) (ts : Tools) (xs ys : List (Array TokenId))
    (h : flatten xs <+: flatten ys) (e : Option End) :
    ((new v ts).deliver xs none).2.toList.flatMap Event.atoms <+:
      ((new v ts).deliver ys e).2.toList.flatMap Event.atoms := by
  rw [(deliver_correct v ts xs none).2.1, (deliver_correct v ts ys e).2.1]
  obtain ⟨es, eq⟩ := Spec.log_prefix v ts h e
  rw [← eq, List.flatMap_append]
  exact List.prefix_append ..

end Glm53
