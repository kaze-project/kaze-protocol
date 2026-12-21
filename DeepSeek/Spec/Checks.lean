import DeepSeek.Spec.Document

namespace DeepSeek.Spec

/-- These are outer-type diagnostics, not general JSON Schema validation. -/
def Parameter.checked (root : Json) (p : Parameter) : Prop :=
  let prop := Glimmer.Schema.property root p.key
  p.flag ≠ .unspecified ∧ prop.unexpected = false ∧
    ∃ k, (p.member prop.hint).kind = some k ∧ Glimmer.Hint.admits prop.hint k = true

/-- Registry and argument checks performed by the parser, independently
of the issue list and the event format. -/
structure Invocation.Checked (ts : Tools) (inv : Invocation) : Prop where
  name : (Tools.splitName inv.name).isSome = true
  registered : (Tools.lookup ts inv.name).isSome = true
  unique : (inv.parameters.map Parameter.key).Nodup
  fields : ∀ p ∈ inv.parameters, p.checked (inv.root ts)
  required : ∀ k ∈ Glimmer.Schema.required (inv.root ts), k ∈ inv.parameters.map Parameter.key

end DeepSeek.Spec
