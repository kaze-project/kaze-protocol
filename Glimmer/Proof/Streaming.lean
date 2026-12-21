import Glimmer.Proof.Batch

namespace Glimmer
open Kaze

namespace Parser

/-- Mathematical model of a client calling the *public* feed repeatedly and
concatenating the packets it receives. This is not the production loop. -/
def deliver (p : Parser) (chunks : List (Array TokenId)) (ending : Option End) :
    Parser × Array Event :=
  match chunks with
  | [] => match ending with
    | none => (p, #[])
    | some r => p.finish r
  | xs :: more =>
    let q := p.feed xs
    let t := deliver q.1 more ending
    (t.1, q.2 ++ t.2)

theorem replay_deliver {A : Type} (p : Parser) (k : Sink A Event) (h : Compatible k) (a : A)
    (chunks : List (Array TokenId)) (ending : Option End) :
    replay k a (p.deliver chunks ending) =
      let q := p.foldChunks k a chunks
      q.1.optionalEnd k q.2 ending := by
  induction chunks generalizing p a with
  | nil =>
    cases ending with
    | none => rfl
    | some r => exact replay_finish p k h a r
  | cons xs more ih =>
    rw [deliver]
    simp only [replay, Array.foldl_append]
    change replay k (Array.foldl k a (p.feed xs).2) ((p.feed xs).1.deliver more ending) = _
    rw [ih]
    simp only [foldChunks, List.foldl_cons, ← replay_feed p k h, replay]

/-- End-to-end streaming refinement, including the event coalescer.
Equality of normalized logs preserves raw data, packet ordering across
channels, field boundaries, tool indices and all diagnostics. -/
theorem deliver_correct (v : Vocab) (ts : Tools) (chunks : List (Array TokenId))
    (ending : Option End) :
    let q := (new v ts).deliver chunks ending
    let d := Spec.run v ts (flatten chunks) ending
    q.1.status = d.status ∧
    q.2.toList.flatMap Event.atoms = d.events.flatMap Event.atoms ∧
    Output.consume {} q.2 = d.result.output := by
  have ea := foldChunks_correct v ts Event.log [] chunks ending
  have eo := foldChunks_correct v ts Output.add {} chunks ending
  have ra := replay_deliver (new v ts) Event.log Event.compatible [] chunks ending
  have ro := replay_deliver (new v ts) Output.add Output.compatible {} chunks ending
  dsimp only at ea eo ra ro
  rw [← ra] at ea
  rw [← ro] at eo
  exact ⟨eo.1.status, by simpa [replay, ← Array.foldl_toList] using ea.2, eo.2⟩

def collected (p : Parser) (chunks : List (Array TokenId)) (ending : Option End) : Result :=
  let (q, es) := p.deliver chunks ending
  ⟨Output.consume {} es, q.status⟩

theorem collected_correct (v : Vocab) (ts : Tools) (chunks : List (Array TokenId))
    (ending : Option End) :
    (new v ts).collected chunks ending = (Spec.run v ts (flatten chunks) ending).result := by
  have h := deliver_correct v ts chunks ending
  simp only [collected, h.2.2, h.1, Spec.Derivation.result]

/-- Includes `none` (live observations), and makes no assumption about the
two partitions except equality of their concatenations. -/
theorem chunk_invariant (v : Vocab) (ts : Tools) (xs ys : List (Array TokenId))
    (ending : Option End) (e : flatten xs = flatten ys) :
    (new v ts).collected xs ending = (new v ts).collected ys ending ∧
    ((new v ts).deliver xs ending).2.toList.flatMap Event.atoms =
      ((new v ts).deliver ys ending).2.toList.flatMap Event.atoms := by
  rw [collected_correct, collected_correct, (deliver_correct v ts xs ending).2.1,
    (deliver_correct v ts ys ending).2.1, e]
  exact ⟨rfl, rfl⟩

theorem stream_eq_parse (v : Vocab) (ts : Tools) (chunks : List (Array TokenId)) (r : End) :
    (new v ts).collected chunks (some r) = parse v ts (flatten chunks).toArray r := by
  rw [collected_correct, parse_correct, List.toList_toArray]

end Parser

theorem Spec.log_prefix (v : Vocab) (ts : Tools) {xs ys : List TokenId} (h : xs <+: ys)
    (ending : Option End) :
    (run v ts xs none).events <+: (run v ts ys ending).events := by
  apply Rule.prefix_mono (emit ts) writerStart
  apply Rule.prefix_mono read start
  apply Rule.prefix_mono utf8 []
  obtain ⟨zs, rfl⟩ := h
  simp only [expand, terminate, List.append_nil, List.flatMap_append, List.append_assoc]
  exact List.prefix_append ..

/-- Rechunking the prefix as well as the continuation is allowed. -/
theorem Parser.events_irrevocable (v : Vocab) (ts : Tools) (xs ys : List (Array TokenId))
    (h : flatten xs <+: flatten ys) (ending : Option End) :
    ((new v ts).deliver xs none).2.toList.flatMap Event.atoms <+:
      ((new v ts).deliver ys ending).2.toList.flatMap Event.atoms := by
  rw [(deliver_correct v ts xs none).2.1, (deliver_correct v ts ys ending).2.1]
  obtain ⟨es, eq⟩ := Spec.log_prefix v ts h ending
  rw [← eq, List.flatMap_append]
  exact List.prefix_append ..

end Glimmer
