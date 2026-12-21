import Kimi.Proof.Template

/-! Without the prompt, an initial run of ordinary text is insufficient
to distinguish a private thought from a public reply. -/
namespace Kimi
open Spec

/-- Both readings occur in normalized assistant continuations. Any
collector that can extend irrevocably to both has no text or calls yet. -/
theorem Spec.ambiguity (ts : Tools) (s : String) :
    let thought : Assistant := {reasoning := some s, content := ""}
    let reply : Assistant := {reasoning := none, content := s}
    bytes s <+: thought.render .unknownPrefill ∧
      bytes s <+: reply.render .unknownPrefill ∧
      ∀ o : Output, o.Stable (thought.expected ts) → o.Stable (reply.expected ts) → o = {} := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [Assistant.render, Assistant.beforeEnd, Assistant.channels, Assistant.suffix,
      List.append_assoc]
  · simp [Assistant.render, Assistant.beforeEnd, Assistant.channels, Assistant.suffix,
      List.append_assoc]
  · rintro ⟨r,c,xs,n⟩ left right
    have hr := right.reasoning
    have hc := left.content
    have hx := left.length
    have hn := left.seals
    simp [Assistant.expected] at hr hc hx hn
    simp [hr, hc, hx, hn]

theorem Parser.undecided (v : Vocab) (ts : Tools) (chunks : List (Array TokenId))
    (s : String) (e : Option End) (wire : expand v (flatten chunks) = bytes s) :
    let r := (new v ts .auto).collected chunks e
    r.output = {} ∧ r.status.unresolved = s.length ∧
      r.status.fault = if e.isSome then some .ambiguous else none := by
  obtain ⟨ps, h, u⟩ := Reads.undecided s
  simp only [collected_correct, run, wire, derive, Kaze.Rule.trace_append, h,
    start, u]
  cases e <;> simp [terminate, Kaze.Rule.trace, utf8, Spec.read, Derivation.result,
    Derivation.status, Scan.position, endAt, stop, Grammar.atEnd, String.length_toList] <;> rfl

end Kimi
