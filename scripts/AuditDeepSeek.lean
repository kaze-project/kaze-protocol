import Lean
import DeepSeek

/-! Audit the executable parser, the specification, proof auxiliaries
and all shared Glimmer library modules imported into DeepSeek. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut used : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Kaze).isPrefixOf mod || (`DeepSeek).isPrefixOf mod || (`Glimmer).isPrefixOf mod then
      n := n + 1
      for decl in data.constants do
        decls := decls + 1
        if decl.isTheorem then thms := thms + 1
        if let .axiomInfo _ := decl then
          throwError "new assumption {decl.name} in {mod}"
        for dep in ← collectAxioms decl.name do
          unless allowed.contains dep do
            throwError "unexpected assumption {dep} used by {decl.name} in {mod}"
          unless used.contains dep do used := used.push dep
  if thms == 0 then throwError "no theorems checked"
  logInfo m!"Checked {n} modules, {decls} declarations, {thms} theorems. Dependencies {used}"

#print axioms DeepSeek.Spec.decode_string
#print axioms DeepSeek.Parser.fastPipeline_eq
#print axioms DeepSeek.Parser.feedRuns_eq
#print axioms DeepSeek.Parser.foldChunks_correct
#print axioms DeepSeek.observe_correct
#print axioms DeepSeek.parse_correct
#print axioms DeepSeek.Parser.deliver_correct
#print axioms DeepSeek.Parser.chunk_invariant
#print axioms DeepSeek.Parser.events_irrevocable
#print axioms DeepSeek.Parser.output_irrevocable
#print axioms DeepSeek.Parser.after_terminal
#print axioms DeepSeek.Parser.template_roundtrip
#print axioms DeepSeek.Parser.template_object
#print axioms DeepSeek.Parser.template_eos
#print axioms DeepSeek.parse_template_eos
#print axioms DeepSeek.Parser.arguments_exact
#print axioms DeepSeek.Parser.coherent
#print axioms DeepSeek.Parser.counts_exact
#print axioms DeepSeek.Parser.complete_iff
#print axioms DeepSeek.Parser.complete_decodes
#print axioms DeepSeek.Spec.checked_iff
#print axioms DeepSeek.Parser.clean_iff
#print axioms DeepSeek.Parser.candidate_iff
#print axioms DeepSeek.Parser.candidate_decodes
#print axioms DeepSeek.Parser.lookahead_bound
#print axioms DeepSeek.Spec.transcript_exact
#print axioms DeepSeek.Parser.names_exact
#print axioms DeepSeek.Parser.closes_exact
#print axioms DeepSeek.Parser.closed_source
#print axioms DeepSeek.Parser.preview_source
#print axioms DeepSeek.Parser.preview_irrevocable
#print axioms DeepSeek.Parser.preview_closed
#print axioms DeepSeek.Parser.content_timely
#print axioms DeepSeek.Parser.preview_timely
#print axioms DeepSeek.Parser.template_prefix
#print axioms DeepSeek.Spec.Template.no_total_inverse
#print axioms DeepSeek.Call.object_iff
#print axioms DeepSeek.Parser.object_available
#print axioms DeepSeek.Result.candidate?_iff
#print axioms DeepSeek.Parser.candidate_available
#print axioms DeepSeek.Parser.finished
#print axioms DeepSeek.Parser.terminal_irrevocable
#print axioms DeepSeek.Parser.candidate_irrevocable
#print axioms DeepSeek.Parser.registered_iff
#print axioms DeepSeek.Parser.routing_independent
#print axioms DeepSeek.Embedded.State.read_value
#print axioms DeepSeek.Spec.Summary.object_exact
#print axioms DeepSeek.Parser.object_fields
#print axioms DeepSeek.Parser.lookup_exact
#print axioms DeepSeek.Parser.preview_object
#print axioms DeepSeek.Spec.Control.witnesses
#print axioms DeepSeek.Parser.call_controls
#print axioms DeepSeek.Parser.before_endThink
#print axioms DeepSeek.Parser.private_events
#print axioms DeepSeek.Parser.chat_no_reasoning
#print axioms DeepSeek.Parser.thinking_reset
#print axioms DeepSeek.Parser.private_prefix
#print axioms DeepSeek.Parser.split_turn
