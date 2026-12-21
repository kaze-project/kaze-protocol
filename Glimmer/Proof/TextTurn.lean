import Glimmer.Proof.Routing

namespace Glimmer.Spec
open Kaze

theorem decode_turn (head body : String) (r : End) :
    Rule.trace utf8 [] (turn head body r) = ([], spelled head body r) := by
  simp only [turn, ordinary, spelled, Rule.trace_append, decode_string, Rule.trace, utf8,
    List.append_nil, List.nil_append, List.append_assoc, List.cons_append]

theorem read_turn (head name body : String) (r : End)
    (hh : Grammar.recipient .initial head = some name) :
    Rule.trace read start (spelled head body r) =
      let next := Grammar.route name
      let y := Rule.trace read (.field next.1 []) (body.toList.map .char ++ [.ctrl (.finish r)])
      (y.1, next.2 ++ y.2) := by
  simp only [spelled, List.append_assoc, start]
  rw [Rule.trace_append, header_exact]
  simp only [List.nil_append, List.cons_append, Rule.trace, read, Scan.pending,
    String.ofList_toList, Grammar.control, hh, Grammar.go, jump]

set_option maxRecDepth 4000 in
theorem recipient_ok (who : Recipient) :
    Grammar.recipient .initial (" to=" ++ who.name) = some who.name := by
  cases who <;> decide

theorem route_ok (who : Recipient) :
    Grammar.route who.name = (.body who.channel, []) := by
  cases who <;> rfl

/-- Unconditional text rendering law, including tool-looking text and
sequences of ordinary bytes spelling special tokens. -/
theorem text_turn (ts : Tools) (who : Recipient) (body : String) (r : End) (k : View) :
    let o := (derive ts (turn (" to=" ++ who.name) body r)).result.output
    k.get o = k.select who.channel body ∧ o.calls.size = 0 := by
  have n := (derive_count ts (turn (" to=" ++ who.name) body r)).2.2
  have m := body_exact k who.channel body.toList r
  simp only [String.ofList_toList] at m
  dsimp only
  rw [projected, n, decode_turn]
  simp only [read_turn _ _ _ _ (recipient_ok who), route_ok, List.nil_append]
  exact m

end Glimmer.Spec

namespace Glimmer.Parser

theorem text_turn (v : Vocab) (ts : Tools) (chunks : List (Array TokenId)) (end? : Option End)
    (who : Spec.Recipient) (body : String) (r : End) (k : View)
    (h : Spec.expand v (flatten chunks) ++ Spec.terminate end? =
      Spec.turn (" to=" ++ who.name) body r) :
    let o := ((new v ts).collected chunks end?).output
    k.get o = k.select who.channel body ∧ o.calls.size = 0 := by
  rw [collected_correct, Spec.run, h]
  exact Spec.text_turn ..

end Glimmer.Parser
