import Glimmer.Input

namespace Glimmer.Spec
open Kaze

/-- The word denoted by a token, in increasing byte offset order. -/
def piece (v : Vocab) (id : TokenId) : List Octet :=
  if id < Vocab.count then
    let l := v.offset id
    let h := v.offset (id+1)
    if l < h ∧ h ≤ v.bytes.size then
      (List.range' l (h-l)).map fun i => Octet.byte (v.atByte i)
    else [.ctrl (.invalid id)]
  else [.ctrl (Vocab.control id)]

def expand (v : Vocab) (ids : List TokenId) : List Octet := ids.flatMap (piece v)

/-- The interval for the second byte of a scalar given its leading byte. -/
def lower (a : Nat) : Nat := if a = 224 then 160 else if a = 240 then 144 else 128
def upper (a : Nat) : Nat := if a = 237 then 159 else if a = 244 then 143 else 191

def decoded (n : Nat) : List UInt8 × List Glyph := ([], [.char (Char.ofNat n)])
def invalid : List UInt8 × List Glyph := ([], [.badUtf8])

/-- A list of bytes being interpreted as a single Unicode scalar.
Earlier positions have been checked on shorter prefixes. -/
def scalar : List UInt8 → List UInt8 × List Glyph
  | [a] =>
    if a.toNat < 128 then decoded a.toNat
    else if 194 ≤ a.toNat ∧ a.toNat ≤ 244 then ([a], [])
    else invalid
  | [a,b] =>
    if lower a.toNat ≤ b.toNat ∧ b.toNat ≤ upper a.toNat then
      if a.toNat < 224 then decoded (64 * (a.toNat - 192) + (b.toNat - 128))
      else ([a,b], [])
    else invalid
  | [a,b,c] =>
    if 128 ≤ c.toNat ∧ c.toNat ≤ 191 then
      if a.toNat < 240 then
        decoded (4096 * (a.toNat - 224) + 64 * (b.toNat - 128) + (c.toNat - 128))
      else ([a,b,c], [])
    else invalid
  | [a,b,c,d] =>
    if 128 ≤ d.toNat ∧ d.toNat ≤ 191 then
      decoded (262144 * (a.toNat - 240) + 4096 * (b.toNat - 128) +
        64 * (c.toNat - 128) + (d.toNat - 128))
    else invalid
  | _ => invalid

def utf8 : Rule (List UInt8) Octet Glyph
  | p, .byte b => scalar (p ++ [b])
  | [], .ctrl c => ([], [.ctrl c])
  | p, .ctrl (.finish r) => ([], [.shortUtf8 r p.length])
  | _, .ctrl _ => invalid

end Glimmer.Spec
