import Kimi.Input
import Glimmer.Spec.Input

namespace Kimi.Spec
open Kaze

/-- Every ordinary rank denotes bytes. Only control IDs outside that range
can supply tag syntax. Invalid IDs also inhabit the control alphabet. -/
def piece (v : Vocab) (x : TokenId) : List Octet :=
  match v.entry? x with
  | some e => e.bytes.data.toList.map Octet.byte
  | none => [.ctrl (Vocab.control x)]

def expand (v : Vocab) (xs : List TokenId) := xs.flatMap (piece v)

def terminate : Option End → List Octet
  | none => []
  | some r => [.ctrl (.finish r)]

/-- A residual list of incomplete bytes, interpreted with the project's
Unicode scalar specification. No special token continues a character. -/
def utf8 : Rule (List UInt8) Octet Part
  | p, .byte b =>
    let (r, gs) := Glimmer.Spec.scalar (p ++ [b])
    (r, gs.map Decode.lift)
  | [], .ctrl c => ([], [.ctrl c])
  | p, .ctrl (.finish r) => ([], [.shortUtf8 r p.length])
  | _, .ctrl _ => ([], [.badUtf8])

def bytes (s : String) : List Octet := s.toByteArray.data.toList.map Octet.byte

def letters (s : String) : List Part :=
  s.toList.map (fun c => .text (String.singleton c))

end Kimi.Spec
