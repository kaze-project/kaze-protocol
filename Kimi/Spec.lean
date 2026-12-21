import Kimi.Spec.Reader
import Kimi.Spec.Emit
import Kimi.Spec.Attribute

/-! Finite input semantics. The result is computed from the complete
structural items and argument history, independently of the event observer.
'none' models a live prefix. An end supplied by the service goes after
the whole list, which itself may already contain a stop or an error. -/
namespace Kimi.Spec
open Kaze

structure Derivation where
  bytes : List UInt8
  scan : Scan
  items : List Item
  ledger : Ledger
  events : List Event

def derive (ts : Tools) (mode : Mode) (wire : List Octet) : Derivation :=
  let chars := Kaze.Rule.trace utf8 [] wire
  let items := Kaze.Rule.trace read (start mode) chars.2
  let calls := Kaze.Rule.trace (emit ts) {} items.2
  ⟨chars.1, items.1, items.2, calls.1, calls.2⟩

def run (v : Vocab) (ts : Tools) (mode : Mode) (ids : List TokenId) (ending : Option End) :=
  derive ts mode (expand v ids ++ terminate ending)

def Derivation.status (d : Derivation) : Status :=
  let x := d.scan.position
  let n := if d.scan.terminal || x.zone == .messageClosed then x.heldBytes else d.bytes.length
  let count := d.ledger.past.length
  {x with terminal := d.scan.terminal, heldBytes := n, closed := count,
          current := d.ledger.active.map fun _ => count}

def Derivation.result (d : Derivation) (ts : Tools) : Result :=
  ⟨d.ledger.publish ts (projection .reasoning d.items) (projection .response d.items), d.status⟩

end Kimi.Spec
