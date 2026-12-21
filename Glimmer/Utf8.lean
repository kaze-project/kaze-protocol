import Glimmer.Input

/-!
Strict streaming UTF-8. The state holds at most three bytes. Reject invalid
input before it can change an argument or change the routing of a message.
-/
namespace Glimmer
open Kaze

inductive Utf8 where
  | ready
  | one (a : UInt8)
  | two (a b : UInt8)
  | three (a b c : UInt8)
  deriving Repr, BEq, Inhabited

namespace Utf8

def size : Utf8 → Nat
  | .ready => 0
  | .one _ => 1
  | .two .. => 2
  | .three .. => 3

@[inline] def between (b l h : UInt8) : Bool := l ≤ b && b ≤ h

@[inline] def cont (b : UInt8) : Bool := between b 0x80 0xBF

/-- Exclude overlong encodings, surrogate code points and values above U+10FFFF. -/
@[inline] def second (a b : UInt8) : Bool :=
  cont b && (a != 0xE0 || b ≥ 0xA0) && (a != 0xED || b < 0xA0) &&
    (a != 0xF0 || b ≥ 0x90) && (a != 0xF4 || b < 0x90)

@[inline] def acc (n : Nat) (b : UInt8) : Nat := 64 * n + (b.toNat - 128)

@[inline] def scalar (n : Nat) : Utf8 × List Glyph := (.ready, [.char (Char.ofNat n)])

def reject : Utf8 × List Glyph := (.ready, [.badUtf8])

@[inline] def ingest : Utf8 → UInt8 → Utf8 × List Glyph
  | .ready, a =>
    if a < 128 then scalar a.toNat
    else if between a 0xC2 0xF4 then (.one a, [])
    else reject
  | .one a, b =>
    if second a b then
      if a < 0xE0 then scalar (acc (a.toNat - 192) b) else (.two a b, [])
    else reject
  | .two a b, c =>
    if cont c then
      if a < 0xF0 then scalar (acc (acc (a.toNat - 224) b) c) else (.three a b c, [])
    else reject
  | .three a b c, d =>
    if cont d then scalar (acc (acc (acc (a.toNat - 240) b) c) d) else reject

@[inline] def step : Rule Utf8 Octet Glyph
  | s, .byte b => s.ingest b
  | .ready, .ctrl c => (.ready, [.ctrl c])
  | s, .ctrl (.finish r) => (.ready, [.shortUtf8 r s.size])
  | _, .ctrl _ => reject

end Utf8
end Glimmer
