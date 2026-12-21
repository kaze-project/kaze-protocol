import Kimi.Grammar

namespace Kimi

structure CallInfo where
  name : String
  wireIndex : Option String
  registered : Bool
  deriving BEq, Repr, Inhabited

def CallInfo.make (tools : Tools) (name : String) (index : Option String) : CallInfo :=
  ⟨name, index, tools.contains name⟩

/-- The first argument error, separate from registration and wire position. -/
inductive Problem where
  | duplicate (key : String)
  | badValue (src : Source) (actual : Option Glimmer.Kind)
  deriving BEq, Repr, Inhabited

def Problem.key (old : Option Problem) (k : String) (duplicate : Bool) : Option Problem :=
  if duplicate then old <|> some (.duplicate k) else old

def Problem.value (old : Option Problem) (src : Source)
    (actual : Option Glimmer.Kind) : Option Problem :=
  if src.ty.accepts actual then old else old <|> some (.badValue src actual)

/-- Slots are zero-based, in order of occurrence. Each occurrence owns all
its deltas, even if the same tool or the same wire index appears again. -/
inductive Event where
  | text (ch : Channel) (s : String)
  | start (i : Nat) (info : CallInfo)
  | beginValue (i : Nat) (src : Source) (first duplicate : Bool)
  | data (i : Nat) (quoted : Bool) (raw : String)
  | endValue (i : Nat) (src : Source) (actual : Option Glimmer.Kind)
  | close (i : Nat) (form : Form) (problem : Option Problem)
  | seal (count : Nat)
  deriving BEq, Repr, Inhabited

namespace Event

def index? : Event → Option Nat
  | .text .. | .seal _ => none
  | .start i .. | .beginValue i .. | .data i .. | .endValue i .. | .close i .. => some i

def memberStart (key : String) (ty : Ty) (first : Bool) : String :=
  (if first then "{" else ",") ++ Glimmer.JsonText.quote key ++ ":" ++
    (if ty == .string then "\"" else "")

/-- Append to exactly one slot. An unfinished or invalid call's string
is diagnostic data and need not be valid JSON. Never patch a previous delta. -/
def arguments : Event → String
  | .beginValue _ (.field key ty) first _ => memberStart key ty first
  | .data _ quoted raw => if quoted then Glimmer.JsonText.escape raw else raw
  | .endValue _ src _ => if src.quoted then "\"" else ""
  | .close _ .empty _ => "{}"
  | .close _ .fields _ => "}"
  | _ => ""

def argumentAt (i : Nat) (e : Event) : String :=
  if e.index? == some i then e.arguments else ""

end Event
end Kimi
