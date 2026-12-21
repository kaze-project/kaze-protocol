import Glm53.Input
import Glimmer.Spec.Input

namespace Glm53.Spec

/-- The byte denotation of an id is a list, before any attempt to form text. -/
def piece (v : Vocab) (id : TokenId) : List Octet :=
  if id < 154820 then
    let l := v.offset id
    let h := v.offset (id+1)
    if l < h ∧ h ≤ v.bytes.size then
      (v.bytes.extract l h).data.toList.map Octet.byte
    else [.ctrl (.invalid id)]
  else [.ctrl (control id)]

def expand (v : Vocab) (ids : List TokenId) : List Octet := ids.flatMap (piece v)

def ending : Option End → List Octet
  | none => []
  | some e => [.ctrl (.finish e)]

/-- The list semantics checks code points using the explicit numerical
bounds of Glimmer.Spec.scalar, independently of the compact decoder. -/
def unicode : Kaze.Rule (List UInt8) Octet Glyph
  | pending, .byte b =>
    let p := Glimmer.Spec.scalar (pending ++ [b])
    (p.1, p.2.map asGlyph)
  | pending, .ctrl c => ([], [boundary pending.length c])

def bytes (s : String) := s.toByteArray.data.toList.map Octet.byte

end Glm53.Spec
