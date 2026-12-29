import Lean
import Glm53

/-! Fail the build on an additional proof assumption in any library module.
Walk imported module declarations, including private auxiliaries. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut used : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Kaze).isPrefixOf mod || (`Glimmer).isPrefixOf mod || (`Glm53).isPrefixOf mod then
      n := n + 1
      for decl in data.constants do
        count := count + 1
        if decl.isTheorem then thms := thms + 1
        if let .axiomInfo _ := decl then
          throwError "new assumption {decl.name} in {mod}"
        for dep in ← collectAxioms decl.name do
          unless allowed.contains dep do
            throwError "unexpected assumption {dep} used by {decl.name} in {mod}"
          unless used.contains dep do used := used.push dep
  if thms == 0 then throwError "no theorems checked"
  logInfo m!"Checked {n} GLM and shared modules, {count} declarations, {thms} theorems. Dependencies {used}"

#print axioms Glm53.parse_correct
#print axioms Glm53.Parser.foldChunks_correct
#print axioms Glm53.Parser.deliver_correct
#print axioms Glm53.Parser.fragments_exact
#print axioms Glm53.Parser.lifecycle
#print axioms Glm53.Parser.close_on_id
#print axioms Glm53.Parser.finish_status
#print axioms Glm53.Parser.finish_snapshot
#print axioms Glm53.Parser.retained_stop
#print axioms Glm53.Parser.raw_delivery
#print axioms Glm53.Parser.text_delivery
#print axioms Glm53.Parser.chunk_invariant
#print axioms Glm53.Parser.wire_invariant
#print axioms Glm53.Parser.stream_eq_parse
#print axioms Glm53.Parser.events_irrevocable
#print axioms Glm53.Parser.output_irrevocable
#print axioms Glm53.Parser.snapshot_exact
#print axioms Glm53.Parser.preview_sound
#print axioms Glm53.Parser.arguments_prefix
#print axioms Glm53.JsonPrefix.prefix_iff
#print axioms Glm53.Generation.mask_iff
#print axioms Glm53.Generation.accepts_writes
#print axioms Glm53.Generation.preserves
#print axioms Glm53.Generation.canonical
#print axioms Glm53.Generation.stop_preserves
#print axioms Glm53.Parser.complete_sound
#print axioms Glm53.Parser.counts_exact
#print axioms Glm53.Parser.complete_decodes
#print axioms Glm53.JSON.assemble
#print axioms Glm53.Spec.pair_parse
#print axioms Glm53.Spec.string_pair
#print axioms Glm53.Parser.decoded_fields
#print axioms Glm53.Parser.template_decoded
#print axioms Glm53.Parser.clean_iff
#print axioms Glm53.Parser.complete_span
#print axioms Glm53.Parser.control_ids
#print axioms Glm53.Parser.lookahead_bound
#print axioms Glm53.Parser.after_terminal
#print axioms Glm53.Parser.template_roundtrip
#print axioms Glm53.Spec.value_exact
#print axioms Glm53.Parser.template_dictionary
#print axioms Glm47.parse_required_string
#print axioms Glm47.ambiguous_integer
#print axioms Glm47.ambiguity_correct
#print axioms Glm47.preferred_unique_iff
#print axioms Glm47.parse_union
#print axioms Glm53.Parser.template_implicit
#print axioms Glm53.Parser.template_terminated
#print axioms Glm53.parse_template
