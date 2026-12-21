import Glimmer.Utf8

/-!
The DeepSeek-V4.1-Flash wire alphabet. DSML and the two thinking markers
are distinguished by ID even though the tokenizer calls them non-special.
Ordinary pieces may start or end within a UTF-8 scalar.
-/
namespace DeepSeek
open Kaze
open Glimmer (Utf8)

abbrev TokenId := Nat

inductive Mode where
  | thinking | chat
  deriving DecidableEq, BEq, Inhabited, Repr

/-- Both official templates end normal prompts with a thinking control.
Six quick instruction tasks instead end with their task token and produce
a continuation with no private reasoning, even in thinking mode. -/
def Mode.fromPrompt? (ids : Array TokenId) : Option Mode :=
  match ids.back? with
  | some 128821 => some .thinking
  | some 128822 | some 128829 | some 128830 | some 128831
  | some 128832 | some 128836 | some 128845 => some .chat
  | _ => none

inductive End where
  | eos | stop | length | cancelled | eof
  deriving DecidableEq, BEq, Inhabited, Repr

inductive Mark where
  | think | endThink | dsml
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Inhabited, Repr

def Mark.text : Mark → String
  | .think => "<think>"
  | .endThink => "</think>"
  | .dsml => "｜DSML｜"

inductive Octet where
  | byte (b : UInt8)
  | marker (m : Mark)
  | finish (r : End)
  | invalid (id : TokenId)
  deriving DecidableEq, BEq, Inhabited, Repr

inductive Atom where
  | char (c : Char)
  | marker (m : Mark)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Inhabited, Repr

@[inline] def Atom.text : Atom → String
  | .char c => String.singleton c
  | .marker m => m.text

abbrev Word := List Atom

def letters (s : String) : Word := s.toList.map Atom.char

def spell (xs : Word) : String := String.join (xs.map Atom.text)

inductive Glyph where
  | atom (a : Atom)
  | finish (reason : End) (held : Nat)
  | invalid (id : TokenId)
  | badUtf8
  deriving Inhabited, Repr, BEq

/-- Only characters and UTF-8 errors are produced by the shared byte decoder. -/
@[inline] def fromByte : Glimmer.Glyph → Glyph
  | .char c => .atom (.char c)
  | _ => .badUtf8

@[inline] def decode : Rule Utf8 Octet Glyph
  | s, .byte b => (s.ingest b).map id (List.map fromByte)
  | s, .finish r => (.ready, [.finish r s.size])
  | .ready, .marker m => (.ready, [.atom (.marker m)])
  | .ready, .invalid i => (.ready, [.invalid i])
  | _, _ => (.ready, [.badUtf8])

/-- The packed table has a 24-bit little-endian directory. Empty spans
correspond to controls and excluded IDs. The bytes can be shared between turns. -/
structure Vocab where
  bytes : ByteArray

namespace Vocab

def count : Nat := 129280

@[inline] def atByte (v : Vocab) (i : Nat) := Glimmer.Vocab.atByte ⟨v.bytes⟩ i
@[inline] def offset (v : Vocab) (i : Nat) := Glimmer.Vocab.offset ⟨v.bytes⟩ i

/-- ByteLevel entries followed by literal, non-special added tokens.
The three in-band controls have their own constructors instead. -/
@[inline] def ordinary (i : TokenId) : Bool :=
  (3 ≤ i && i < 128000) || (128799 ≤ i && i < 128821) ||
    i == 128823 || i == 128824 || (128826 ≤ i && i < 128846) ||
    (129264 ≤ i && i < 129271)

def control : TokenId → Octet
  | 1 => .finish .eos
  | 128821 => .marker .think
  | 128822 => .marker .endThink
  | 128825 => .marker .dsml
  | id => .invalid id

@[specialize] def readRange {A : Type} (v : Vocab) (k : Sink A Octet)
    (a : A) (i : Nat) : Nat → A
  | 0 => a
  | n+1 => readRange v k (k a (.byte (v.atByte i))) (i+1) n

@[inline] def feedId {A : Type} (v : Vocab) (k : Sink A Octet) (a : A) (id : TokenId) : A :=
  if ordinary id then
    let lo := v.offset id
    let hi := v.offset (id+1)
    if lo < hi ∧ hi ≤ v.bytes.size then v.readRange k a lo (hi-lo)
    else k a (.invalid id)
  else k a (control id)

def wellFormed (v : Vocab) : Bool := Id.run do
  if v.offset 0 != 3 * (count + 1) || v.offset count != v.bytes.size then return false
  let mut lo := v.offset 0
  for i in [:count] do
    let hi := v.offset (i+1)
    if hi < lo || hi - lo > 128 || ordinary i != (lo < hi) then return false
    lo := hi
  return true

def load (path : System.FilePath := "data/deepseek-v41.bpe") : IO Vocab := do
  let v : Vocab := ⟨← IO.FS.readBinFile path⟩
  unless v.wellFormed do throw (IO.userError s!"Invalid DeepSeek-V4.1 vocabulary at {path}")
  return v

end Vocab
end DeepSeek
