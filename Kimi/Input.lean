import Glimmer.Utf8

/-!
K3 control IDs are disjoint from all ordinary BPE bytes. A vocabulary entry
can cache a whole UTF-8 string. The semantics of both representations is a
sequence of bytes, including when one scalar straddles several tokens.
-/
namespace Kimi
open Kaze
open Glimmer (Utf8)

abbrev TokenId := Nat

inductive End where
  | eom | eos | stop | length | cancelled | eof
  deriving BEq, Repr, Inhabited, DecidableEq

inductive Mark where
  | opening | closing
  deriving BEq, Repr, Inhabited, DecidableEq

inductive Control where
  | tag (m : Mark)
  | sep
  | finish (reason : End)
  | invalid (id : TokenId)
  deriving BEq, Repr, Inhabited

inductive Octet where
  | byte (b : UInt8)
  | ctrl (c : Control)
  deriving BEq, Repr, Inhabited

/-- A run of ordinary text, a structural control, or a decoding failure. -/
inductive Part where
  | text (s : String)
  | ctrl (c : Control)
  | badUtf8
  | shortUtf8 (reason : End) (held : Nat)
  deriving BEq, Repr, Inhabited

inductive Entry where
  | text (s : String)
  | fragment (bytes : ByteArray)
  deriving Inhabited

namespace Entry

def ofBytes (bs : ByteArray) : Entry :=
  match String.fromUTF8? bs with
  | some s => .text s
  | none => .fragment bs

def bytes : Entry → ByteArray
  | .text s => s.toByteArray
  | .fragment bs => bs

end Entry

structure Vocab where
  entries : Array Entry

namespace Vocab

def count : Nat := 163584

def control : TokenId → Control
  | 163587 => .tag .opening
  | 163588 => .tag .closing
  | 163589 => .sep
  | 163586 => .finish .eom
  | 163585 => .finish .eos
  | i => .invalid i

/-- Missing entries are errors, even for a partial or user-built vocabulary. -/
@[inline] def entry? (v : Vocab) (x : TokenId) : Option Entry :=
  if x < count then v.entries[x]? else none

end Vocab

namespace Decode

def lift : Glimmer.Glyph → Part
  | .char c => .text (String.singleton c)
  | _ => .badUtf8

@[inline] def boundary : Utf8 → Control → Part
  | .ready, c => .ctrl c
  | s, .finish r => .shortUtf8 r s.size
  | _, _ => .badUtf8

/-- Scalar path for token fragments and interrupted scalars. -/
@[inline] def step : Rule Utf8 Octet Part
  | s, .byte b => Prod.map id (List.map lift) (s.ingest b)
  | s, .ctrl c => (.ready, [boundary s c])

variable {A : Type}

@[inline] def push (k : Sink A Part) (p : Utf8 × A) (x : Octet) : Utf8 × A :=
  Kaze.Rule.push step k p x

/-- A cached run is usable only on a scalar boundary. With a pending byte
prefix, even a valid ASCII token can cause a UTF-8 error. -/
@[inline] def feedEntry (k : Sink A Part) (p : Utf8 × A) (e : Entry) : Utf8 × A :=
  match p.1, e with
  | .ready, .text s => if s.isEmpty then p else (.ready, k p.2 (.text s))
  | _, _ => e.bytes.data.foldl (fun q b => push k q (.byte b)) p

@[inline] def feedId (v : Vocab) (k : Sink A Part) (p : Utf8 × A) (x : TokenId) : Utf8 × A :=
  match v.entry? x with
  | some e => feedEntry k p e
  | none => push k p (.ctrl (Vocab.control x))

end Decode
end Kimi
