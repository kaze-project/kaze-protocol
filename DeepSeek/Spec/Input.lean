import DeepSeek.Input
import Glimmer.Spec.Input

namespace DeepSeek.Spec
open Kaze

/-- Denotation of an ID, independent of the streaming byte traversal. -/
def piece (v : Vocab) (id : TokenId) : List Octet :=
  if Vocab.ordinary id then
    let l := v.offset id
    let h := v.offset (id+1)
    if l < h ∧ h ≤ v.bytes.size then
      (List.range' l (h-l)).map fun i => Octet.byte (v.atByte i)
    else [.invalid id]
  else [Vocab.control id]

def expand (v : Vocab) (ids : List TokenId) : List Octet := ids.flatMap (piece v)

def terminate : Option End → List Octet
  | none => []
  | some r => [.finish r]

/-- Interpret UTF-8 by the allowed numeric intervals, using a list
of all bytes since the last complete scalar. -/
def utf8 : Rule (List UInt8) Octet Glyph
  | p, .byte b => (Glimmer.Spec.scalar (p ++ [b])).map id (List.map fromByte)
  | p, .finish r => ([], [.finish r p.length])
  | [], .marker m => ([], [.atom (.marker m)])
  | [], .invalid i => ([], [.invalid i])
  | _, _ => ([], [.badUtf8])

def ordinary (s : String) : List Octet := s.toByteArray.data.toList.map Octet.byte

end DeepSeek.Spec
