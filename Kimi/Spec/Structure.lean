import Kimi.Spec

/-! An independent grammar for the call subsequence of the XTML items.
A finite derivation is allowed to end in every stage. -/
namespace Kimi.Spec

inductive Stage where
  | outside | call (form : Form) | field | json
  deriving Repr, Inhabited

def stage : Zone → Stage
  | .call f => .call f
  | .argument => .field
  | .json => .json
  | _ => .outside

def move : Stage → Item → Option Stage
  | .outside, .text .. | .outside, .endTools => some .outside
  | .outside, .beginCall .. => some (.call .empty)
  | .call .empty, .beginValue (.field ..)
  | .call .fields, .beginValue (.field ..) => some .field
  | .call .empty, .beginValue .json => some .json
  | .field, .data _ => some .field
  | .field, .endValue => some (.call .fields)
  | .json, .data _ => some .json
  | .json, .endValue => some (.call .json)
  | .call _, .endCall => some .outside
  | _, _ => none

def walk (s : Stage) : List Item → Option Stage
  | [] => some s
  | x :: xs => (move s x).bind (fun t => walk t xs)

def Ledger.stage (l : Ledger) : Stage :=
  match l.active with
  | none => .outside
  | some c =>
    match c.body with
    | .fields fs => .call (if fs.isEmpty then .empty else .fields)
    | .field .. => .field
    | .raw _ => .json
    | .afterRaw _ => .call .json

def dataChars (s : String) := s.toList.map (fun c => Item.data (String.singleton c))

/-- Erase channel text and outer seals. Keep every item inside every call,
including field delimiters, and normalize data to Unicode scalars. -/
def structural : Item → List Item
  | .text .. | .endTools => []
  | .data s => dataChars s
  | x => [x]

def Field.items (f : Field) : List Item :=
  .beginValue (.field f.key f.ty) :: dataChars f.raw ++ [.endValue]

def Args.items : Args → List Item
  | .fields fs => fs.flatMap Field.items
  | .raw s => .beginValue .json :: dataChars s ++ [.endValue]

def Draft.items : Draft → List Item
  | .fields fs => fs.flatMap Field.items
  | .field fs k ty s => fs.flatMap Field.items ++ (.beginValue (.field k ty) :: dataChars s)
  | .raw s => .beginValue .json :: dataChars s
  | .afterRaw s => .beginValue .json :: dataChars s ++ [.endValue]

def invocation (c : Invocation Args) : List Item :=
  .beginCall c.name c.wireIndex :: c.body.items ++ [.endCall]

def partialCall (c : Invocation Draft) : List Item :=
  .beginCall c.name c.wireIndex :: c.body.items

def Ledger.items (l : Ledger) :=
  l.past.flatMap invocation ++ l.active.toList.flatMap partialCall

structure Counts where
  starts : Nat := 0
  closes : Nat := 0
  sealedCount : Nat := 0
  deriving Inhabited, Repr

def Counts.add (c : Counts) : Item → Counts
  | .beginCall .. => {c with starts := c.starts + 1}
  | .endCall => {c with closes := c.closes + 1}
  | .endTools => {c with sealedCount := max c.sealedCount c.closes}
  | _ => c

def Ledger.counts (l : Ledger) : Counts :=
  ⟨l.past.length + l.active.toList.length, l.past.length, l.sealedCount⟩

end Kimi.Spec
