import Kaze

open Kaze.Glimmer

#print axioms chunk_invariance
#print axioms parser_correct
#print axioms prefix_safe
#print axioms pending_bound

private def bytes (s : String) : Bytes := s.toUTF8.data.toList

def main : IO Unit := do
  -- The apparent close inside the value diverges at its last byte.
  let value := bytes "中文🔨</atem:parameterX"
  let rest := bytes "\n</atem:invoke>"
  let input := value ++ closeTag ++ rest
  let expected := (value, EndState.closed rest)
  for i in [0:input.length + 1] do
    unless parse [input.take i, [], input.drop i] == expected do
      throw <| IO.userError s!"Failed at byte boundary {i}"
  unless parse (input.map fun b => [b]) == expected do
    throw <| IO.userError "Failed on single-byte chunks"
  let truncated := bytes "</atem:para"
  unless stream (.pending []) [value, truncated] == (value, State.pending truncated) &&
      parse [value, truncated] == (value ++ truncated, EndState.incomplete) do
    throw <| IO.userError "Truncation changed the value or completed the call"
  IO.println "ATEM checks passed"
