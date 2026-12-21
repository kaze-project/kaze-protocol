import Glimmer.Utf8

/-!
GLM-5.3 uses a ByteLevel vocabulary and *dedicated* added tokens. Spelling
an added token with bytes does not give it any control authority.
-/
namespace Glm53

abbrev TokenId := Nat

inductive End where
  | eos | user | observation
  | eof | stop | length | cancelled
  deriving BEq, DecidableEq, Inhabited, Repr

inductive Fault where
  | invalidToken (id : TokenId)
  | invalidUtf8 | incompleteUtf8
  | incompleteReasoning | incompleteTool
  | invalidName | expectedKeyOrClose | expectedValue | invalidJson | trailingText
  deriving BEq, DecidableEq, Inhabited, Repr

inductive Tag where
  | think | endThink | call | endCall | key | endKey | value | endValue
  | literal (text : String)
  deriving BEq, DecidableEq, Inhabited, Repr

def Tag.text : Tag → String
  | .think => "<think>"
  | .endThink => "</think>"
  | .call => "<tool_call>"
  | .endCall => "</tool_call>"
  | .key => "<arg_key>"
  | .endKey => "</arg_key>"
  | .value => "<arg_value>"
  | .endValue => "</arg_value>"
  | .literal s => s

inductive Control where
  | tag (mark : Tag)
  | finish (reason : End)
  | invalid (id : TokenId)
  deriving BEq, DecidableEq, Inhabited, Repr

/-- Keep all non-special added tokens, including the ones with no syntax
in a generated assistant turn. The other prompt-only ids are errors. -/
def control : TokenId → Control
  | 154820 => .finish .eos
  | 154827 => .finish .user
  | 154829 => .finish .observation
  | 154838 => .tag (.literal "<|code_prefix|>")
  | 154839 => .tag (.literal "<|code_middle|>")
  | 154840 => .tag (.literal "<|code_suffix|>")
  | 154841 => .tag .think
  | 154842 => .tag .endThink
  | 154843 => .tag .call
  | 154844 => .tag .endCall
  | 154845 => .tag (.literal "<tool_response>")
  | 154846 => .tag (.literal "</tool_response>")
  | 154847 => .tag .key
  | 154848 => .tag .endKey
  | 154849 => .tag .value
  | 154850 => .tag .endValue
  | 154851 => .tag (.literal "/nothink")
  | 154852 => .tag (.literal "<|begin_of_box|>")
  | 154853 => .tag (.literal "<|end_of_box|>")
  | 154854 => .tag (.literal "<|image|>")
  | 154855 => .tag (.literal "<|video|>")
  | i => .invalid i

inductive Octet where
  | byte (b : UInt8)
  | ctrl (c : Control)
  deriving BEq, DecidableEq, Inhabited, Repr

inductive Glyph where
  | char (c : Char)
  | tag (m : Tag)
  | finish (reason : End) (pending : Nat)
  | error (fault : Fault)
  deriving BEq, DecidableEq, Inhabited, Repr

/-- Packed directory of 24-bit offsets followed by unmodified BPE bytes. -/
structure Vocab where
  bytes : ByteArray

namespace Vocab

def count : Nat := 154820

@[inline] def offset (v : Vocab) (i : Nat) : Nat := Glimmer.Vocab.offset ⟨v.bytes⟩ i

def wellFormed (v : Vocab) : Bool := Id.run do
  if v.offset 0 != 3 * (count + 1) || v.offset count != v.bytes.size then return false
  let mut last := v.offset 0
  for i in [1:count + 1] do
    let j := v.offset i
    if j ≤ last || j - last > 512 then return false
    last := j
  return true

def load (path : System.FilePath := "data/glm53.bpe") : IO Vocab := do
  let v : Vocab := ⟨← IO.FS.readBinFile path⟩
  unless v.wellFormed do throw (IO.userError s!"Invalid GLM-5.3 vocabulary at {path}")
  return v

end Vocab

/-- Only the byte transition of the common decoder is used. -/
def asGlyph : Glimmer.Glyph → Glyph
  | .char c => .char c
  | _ => .error .invalidUtf8

def boundary (n : Nat) : Control → Glyph
  | .finish r => .finish r n
  | .tag t => if n == 0 then .tag t else .error .invalidUtf8
  | .invalid i => .error (.invalidToken i)

@[inline] def decode : Kaze.Rule Glimmer.Utf8 Octet Glyph
  | u, .byte b =>
    let p := u.ingest b
    (p.1, p.2.map asGlyph)
  | u, .ctrl c => (.ready, [boundary u.size c])

end Glm53
