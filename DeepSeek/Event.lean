import DeepSeek.Tools
import DeepSeek.Grammar

namespace DeepSeek
open Glimmer (Hint)

/-- Only a missing `string` attribute can require waiting for a whole
field. Both explicit encodings release argument bytes immediately. -/
inductive Encoding where
  | quoted | verbatim | infer
  deriving Inhabited, Repr, BEq, DecidableEq

def Flag.encoding (flag : Flag) (hint : Hint) : Encoding :=
  match flag with
  | .string => .quoted
  | .json => .verbatim
  | .unspecified => if Hint.onlyString hint then .quoted else .infer

def Encoding.beginQuote : Encoding → String
  | .quoted => "\""
  | _ => ""

def Encoding.fragment (enc : Encoding) (s : String) : String :=
  match enc with
  | .quoted => Glimmer.JsonText.escape s
  | .verbatim => s
  | .infer => ""

inductive Issue where
  | invalidName
  | unknownTool
  | duplicate (key : String)
  | missingFlag (key : String)
  | invalidJson (key : String)
  | unexpected (key : String)
  | typeMismatch (key : String)
  | missing (key : String)
  deriving Inhabited, Repr, BEq

/-- Per-turn deltas. Each `start` allocates a zero-based call index.
A `close` commits the closing brace, a `seal` confirms the outer block. -/
inductive Event where
  | text (channel : Channel) (s : String)
  | start (index : Nat) (info : CallInfo)
  | field (index : Nat) (key : String) (flag : Flag) (enc : Encoding) (first extra : Bool)
  | data (index : Nat) (enc : Encoding) (raw : String)
  | endField (index : Nat) (key : String) (kind : Option Kind) (tail : String) (mismatch : Bool)
  | duplicate (index : Nat) (key : String)
  | close (index : Nat) (valid : Bool) (missing : List String)
  | seal (count : Nat)
  deriving Inhabited, Repr, BEq

namespace Event

def index? : Event → Option Nat
  | .text .. | .seal _ => none
  | .start i .. | .field i .. | .data i .. | .endField i .. | .duplicate i .. | .close i .. => some i

/-- Concatenate for a single index. A prefix may be invalid JSON.
Use the close and validation information before consuming the object. -/
def arguments : Event → String
  | .start .. => "{"
  | .field _ k _ enc first _ =>
    (if first then "" else ", ") ++ Glimmer.JsonText.quote k ++ ": " ++ enc.beginQuote
  | .data _ enc s => enc.fragment s
  | .endField _ _ _ tail _ => tail
  | .close .. => "}"
  | _ => ""

def argumentAt (i : Nat) (e : Event) : String :=
  if e.index? == some i then e.arguments else ""

def issues : Event → List Issue
  | .start _ t =>
    if !t.validName then [.invalidName] else if !t.registered then [.unknownTool] else []
  | .field _ k f _ _ extra =>
    (if f == .unspecified then [.missingFlag k] else []) ++ (if extra then [.unexpected k] else [])
  | .endField _ k kind _ mismatch =>
    if kind.isNone then [.invalidJson k] else if mismatch then [.typeMismatch k] else []
  | .duplicate _ k => [.duplicate k]
  | .close _ _ missing => missing.map Issue.missing
  | _ => []

end Event
end DeepSeek
