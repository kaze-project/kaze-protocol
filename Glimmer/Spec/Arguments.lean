import Glimmer.Spec.Emit

namespace Glimmer.Spec

/-- One ATEM parameter, with arbitrary subdivision of its raw spelling. -/
structure Parameter where
  key : String
  pieces : List String
  recovered : Bool := false
  deriving Inhabited, Repr

def Parameter.items (p : Parameter) : List Item :=
  .param p.key :: p.pieces.map Item.data ++ [.endParam p.recovered]

def Parameter.memberText (root : Json) (p : Parameter) : String :=
  let hint := (Schema.property root p.key).hint
  JsonText.quote p.key ++ ": " ++ (encodeValue hint (String.join p.pieces)).json

/-- Batch semantics of an object. Iterate over the parameters in wire order
retaining only the first spelling of each key. -/
def members (root : Json) (seen : List String) : List Parameter → List String
  | [] => []
  | p :: ps =>
    if seen.contains p.key then members root seen ps
    else p.memberText root :: members root (seen ++ [p.key]) ps

def objectText (root : Json) (params : List Parameter) : String :=
  "{" ++ String.intercalate ", " (members root [] params) ++ "}"

def invocation (name : String) (params : List Parameter) : List Item :=
  .invoke name :: params.flatMap Parameter.items ++ [.endInvoke]

end Glimmer.Spec
