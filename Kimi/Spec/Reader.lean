import Kimi.Grammar
import Kimi.Spec.Input

/-! The scalar XTML semantics. A header is precisely the sequence of
ordinary characters following OPEN/CLOSE through the next SEP. -/
namespace Kimi.Spec

inductive Scan where
  | content (zone : Zone) (undecided : List Char)
  | delimiter (zone : Zone) (undecided : List Char) (mark : Mark) (name : List Char)
  | stopped (exit : Exit)
  deriving Inhabited, Repr

def start (mode : Mode) : Scan := .content (.start mode) []

def Scan.position : Scan → Exit
  | .content z pending => {zone := z, unresolved := pending.length}
  | .delimiter z pending m chars =>
    {zone := z, tag := some m, heldChars := chars.length, unresolved := pending.length}
  | .stopped e => e

def Scan.terminal : Scan → Bool
  | .stopped _ => true
  | _ => false

abbrev Reading := Scan × List Item

def stop (x : Exit) (fault : Option Fault) (reason : Option End := none)
    (n : Nat := 0) : Reading :=
  (.stopped {x with fault, reason, heldBytes := n}, [])

def endAt (x : Exit) (r : End) (n : Nat) : Reading :=
  let issue := if n > 0 then some Fault.incompleteUtf8
    else if x.tag.isSome then some .incompleteTag else Grammar.atEnd x.zone
  stop x issue (some r) n

def ordinary (z : Zone) (pending : List Char) (s : String) : Reading :=
  match Grammar.route z with
  | .say ch dest => (.content dest pending, [.text ch s])
  | .value => (.content z pending, [.data s])
  | .hold => (.content z (pending ++ s.toList), [])
  | .ignore => (.content z pending, [])
  | .whitespace =>
    if s.toList.all Kaze.jsonWhitespace then (.content z pending, [])
    else stop (.content z pending : Scan).position (some .unexpectedText)

def interpret (z : Zone) (pending : List Char) (m : Mark) (cs : List Char) : Reading :=
  match Grammar.tag z (String.ofList pending) m (String.ofList cs) with
  | some (dest, items) => (.content dest [], items)
  | none => stop (.delimiter z pending m cs : Scan).position (some .invalidTag)

/-- Ordinary letters cannot create controls, including in headers. -/
def read : Kaze.Rule Scan Part Item
  | .stopped e, _ => (.stopped e, [])
  | .content .messageClosed h, .ctrl (.finish r)
  | .content .messageClosed h, .shortUtf8 r _ =>
    endAt (.content .messageClosed h : Scan).position r 0
  | .content .messageClosed h, _ => (.content .messageClosed h, [])
  | .delimiter z p m cs, .ctrl .sep => interpret z p m cs
  | .delimiter z p m cs, .text s => (.delimiter z p m (cs ++ s.toList), [])
  | .content z p, .ctrl (.tag m) => (.delimiter z p m [], [])
  | .content z p, .text s => ordinary z p s
  | a, .ctrl (.finish r) => endAt a.position r 0
  | a, .shortUtf8 r n => endAt a.position r n
  | a, .badUtf8 => stop a.position (some .invalidUtf8)
  | a, .ctrl (.invalid i) => stop a.position (some (.invalidToken i))
  | a, _ => stop a.position (some .unexpectedControl)

/-- Joined text of exactly one channel, independent of packet boundaries. -/
def projection (ch : Channel) (xs : List Item) : String :=
  String.join (xs.filterMap fun
    | .text c s => if ch = c then some s else none
    | _ => none)

end Kimi.Spec
