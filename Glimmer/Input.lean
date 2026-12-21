import Kaze.Stream

/-!
Input alphabet. An ordinary token is a byte string, even when decoding that
one token by itself would fail. Controls occupy a disjoint sum. There is no
search for the printed spellings of special tokens.
-/
namespace Glimmer
open Kaze

abbrev TokenId := Nat

/-- How the stream actually ended. The first two come from the vocabulary. -/
inductive End where
  | eot | eos | stop | length | cancelled | eof
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Control where
  | start | message | eom | finish (reason : End) | invalid (token : TokenId)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Octet where
  | byte (b : UInt8) | ctrl (c : Control)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A special token cannot continue an unfinished scalar. -/
inductive Glyph where
  | char (c : Char)
  | ctrl (c : Control)
  | badUtf8
  | shortUtf8 (reason : End) (held : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Packed, shareable across requests. The directory has 200001 absolute
24-bit little-endian offsets. All reads are total, including on bad tables. -/
structure Vocab where
  bytes : ByteArray

namespace Vocab

def count : Nat := 200000

@[inline] def atByte (v : Vocab) (i : Nat) : UInt8 :=
  if h : i < v.bytes.size then v.bytes[i] else 0

@[inline] def offset (v : Vocab) (id : Nat) : Nat :=
  let j := 3 * id
  (v.atByte j).toNat + 256 * ((v.atByte (j+1)).toNat + 256 * (v.atByte (j+2)).toNat)

def control : TokenId → Control
  | 200022 => .start
  | 200023 => .message
  | 200007 => .eom
  | 200008 => .finish .eot
  | 200001 => .finish .eos
  | id => .invalid id

/-- Traverse the bytes in-place. No array slicing or whole-response decoding. -/
@[specialize] def readRange {A : Type} (v : Vocab) (k : Sink A Octet)
    (a : A) (i : Nat) : Nat → A
  | 0 => a
  | n+1 => readRange v k (k a (.byte (v.atByte i))) (i+1) n

@[inline] def feedId {A : Type} (v : Vocab) (k : Sink A Octet) (a : A) (id : TokenId) : A :=
  if id < count then
    let lo := v.offset id
    let hi := v.offset (id+1)
    if lo < hi ∧ hi ≤ v.bytes.size then
      v.readRange k a lo (hi-lo)
    else
      k a (.ctrl (.invalid id))
  else k a (.ctrl (control id))

/-- Structural check for a file at the IO boundary. `scripts/export_vocab.py
--check` additionally verifies the entire mapping against tokenizer.json. -/
def wellFormed (v : Vocab) : Bool := Id.run do
  if v.offset 0 != 3 * (count + 1) || v.offset count != v.bytes.size then return false
  let mut last := v.offset 0
  for i in [1:count+1] do
    let j := v.offset i
    if j ≤ last || j - last > 113 then return false
    last := j
  return true

def load (path : System.FilePath := "data/glimmer.bpe") : IO Vocab := do
  let v : Vocab := ⟨← IO.FS.readBinFile path⟩
  unless v.wellFormed do throw (IO.userError s!"Invalid Glimmer vocabulary at {path}")
  return v

end Vocab
end Glimmer
