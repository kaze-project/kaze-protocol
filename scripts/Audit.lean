import Lean
import Glimmer
import Kimi

/-! Fail the build on an additional proof assumption in any library module.
Walk imported module declarations, including private auxiliaries. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut kimiModules : Nat := 0
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut used : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Kimi).isPrefixOf mod then kimiModules := kimiModules + 1
    if (`Kaze).isPrefixOf mod || (`Glimmer).isPrefixOf mod || (`Kimi).isPrefixOf mod then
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
  if kimiModules == 0 then throwError "Kimi missing"
  logInfo m!"Checked {n} library modules (including {kimiModules} Kimi modules), {count} declarations, {thms} theorems. Dependencies {used}"

#print axioms Glimmer.parse_correct
#print axioms Glimmer.Parser.deliver_correct
#print axioms Glimmer.Parser.chunk_invariant
#print axioms Glimmer.Parser.events_irrevocable
#print axioms Glimmer.Parser.output_irrevocable
#print axioms Glimmer.Parser.complete_sound
#print axioms Glimmer.Parser.counts_exact
#print axioms Glimmer.Parser.text_turn
#print axioms Glimmer.Parser.tool_turn
#print axioms Glimmer.Parser.template_roundtrip
#print axioms Glimmer.Parser.template_terminated
#print axioms Glimmer.parse_template
#print axioms Glimmer.Parser.blocks_exact
#print axioms Glimmer.Parser.clean_sound
#print axioms Glimmer.Output.Stable.clean
#print axioms Glimmer.Parser.lookahead_bound
#print axioms Glimmer.Spec.decode_attribute
#print axioms Glimmer.JsonText.Cursor.classify_trim
#print axioms Glimmer.Parser.snapshot_exact
#print axioms Glimmer.Parser.preview_sound
#print axioms Glimmer.Parser.arguments_prefix
#print axioms Glimmer.JsonText.Cursor.forced_run
#print axioms Glimmer.JsonText.Cursor.forced_text
#print axioms Glimmer.Parser.template_eom
#print axioms Glimmer.Json.parse_iff
#print axioms Glimmer.Json.parse_quote
#print axioms Glimmer.JsonText.quote_injective
#print axioms Glimmer.string_roundtrip
#print axioms Glimmer.Spec.checked_iff
#print axioms Glimmer.Parser.clean_iff
#print axioms Glimmer.Parser.complete_decodes
#print axioms Glimmer.Json.parse_object

#print axioms Kimi.parse_correct
#print axioms Kimi.Parser.deliver_correct
#print axioms Kimi.Parser.chunk_invariant
#print axioms Kimi.Parser.stream_eq_parse
#print axioms Kimi.Parser.retokenize
#print axioms Kimi.Parser.events_irrevocable
#print axioms Kimi.Parser.output_irrevocable
#print axioms Kimi.Parser.after_terminal
#print axioms Kimi.Parser.finish_no_events
#print axioms Kimi.Parser.counts_exact
#print axioms Kimi.Parser.snapshot_exact
#print axioms Kimi.Parser.complete_iff
#print axioms Kimi.Parser.candidate_iff
#print axioms Kimi.Parser.complete_sound
#print axioms Kimi.Parser.complete_decodes
#print axioms Kimi.Parser.template_roundtrip
#print axioms Kimi.Parser.template_before_end
#print axioms Kimi.parse_template
#print axioms Kimi.Spec.unescape_escape
#print axioms Kimi.Spec.decode_string
#print axioms Kimi.Spec.checked_iff
#print axioms Kimi.Entry.bytes_ofBytes
#print axioms Kimi.Parser.lookahead_bound
#print axioms Kimi.Parser.text_now
#print axioms Kimi.Parser.field_now
#print axioms Kimi.Parser.raw_now
#print axioms Kimi.Parser.cutoffs_stable
#print axioms Kimi.Mode.ofPrompt_iff
#print axioms Kimi.Parser.template_prefix
#print axioms Kimi.Parser.name_ready
#print axioms Kimi.Parser.calls_ready
#print axioms Kimi.Spec.ambiguity
#print axioms Kimi.Spec.no_text_decoder
#print axioms Kimi.Parser.undecided
#print axioms Kimi.Parser.blockClosed_iff
#print axioms Kimi.Parser.blockClosed_closed
#print axioms Kimi.Parser.deltas_exact
#print axioms Kimi.Parser.slot_deltas
#print axioms Kimi.Parser.arguments_prefix
