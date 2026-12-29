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

namespace Spec

/-- Detokenizing an argument block erases the distinction between XTML
controls and the same UTF-8 spelling in an ordinary string. -/
def argumentBytes (args : Args) : List UInt8 :=
  args.render.flatMap fun
    | .byte b => [b]
    | .ctrl (.tag .opening) => "<|open|>".toByteArray.data.toList
    | .ctrl (.tag .closing) => "<|close|>".toByteArray.data.toList
    | .ctrl .sep => "<|sep|>".toByteArray.data.toList
    | .ctrl _ => []

/-- Even a whole, valid block with distinct keys does not determine the
arguments once control IDs have been erased. A literal close followed by
a complete opening header can also be a real field boundary. -/
theorem no_text_decoder :
    ¬ ∃ decode : List UInt8 → String, ∀ fs : List Field,
      (Args.fields fs).problem = none →
      decode (argumentBytes (.fields fs)) = (Args.fields fs).text := by
  let one : List Field := [⟨"a", .string,
    "x<|close|>argument<|sep|><|open|>argument key=\"b\" type=\"string\"<|sep|>y"⟩]
  let two : List Field := [⟨"a", .string, "x"⟩, ⟨"b", .string, "y"⟩]
  rintro ⟨decode, exactArgs⟩
  have same : argumentBytes (.fields one) = argumentBytes (.fields two) := by rfl
  have different : (Args.fields one).text ≠ (Args.fields two).text := by
    simp only [one, two, Args.text, objectText, interior, List.map, Field.member, Field.value,
      Glimmer.JsonText.quote, Glimmer.JsonText.escape, String.foldl_eq_foldl_toList]
    decide
  exact different ((exactArgs one rfl).symm.trans ((congrArg decode same).trans (exactArgs two rfl)))

end Spec
end Kimi
