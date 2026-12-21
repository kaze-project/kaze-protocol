import Glimmer.Spec.Input
import Glimmer.Spec.Reader
import Glimmer.Spec.Emit
import Glimmer.Result
import Glimmer.Spec.Template

/-!
Finite input specification. The three words (octets, Unicode with controls,
typed protocol items) are interpreted as whole lists. Status is taken from
the residuals of these derivations. No implementation states or feed
operations are used here.
-/
namespace Glimmer.Spec
open Kaze

structure Derivation where
  bytes : List UInt8
  scan : Scan
  writer : Writer
  events : List Event

def derive (ts : Tools) (wire : List Octet) : Derivation :=
  let chars := Rule.trace utf8 [] wire
  let items := Rule.trace read start chars.2
  let out := Rule.trace (emit ts) writerStart items.2
  ⟨chars.1, items.1, out.1, out.2⟩

def terminate : Option End → List Octet
  | none => []
  | some r => [.ctrl (.finish r)]

/-- `none` describes a live prefix. `some r` describes finalization, including
a stop stripped by the serving layer, budget exhaustion, or cancellation. -/
def run (v : Vocab) (ts : Tools) (ids : List TokenId) (ending : Option End) : Derivation :=
  derive ts (expand v ids ++ terminate ending)

def Derivation.status (d : Derivation) : Status :=
  let (n, cur) := match d.writer with
    | .between n _ => (n, none)
    | .call n .. => (n, some n)
  match d.scan with
  | .done x => ⟨x.zone, true, x.reason, x.fault, n, cur, x.heldChars, x.heldBytes⟩
  | .field z xs => ⟨z, false, none, none, n, cur, (Scan.pending z xs).length, d.bytes.length⟩

def Derivation.result (d : Derivation) : Result :=
  ⟨d.events.foldl Output.add {}, d.status⟩

end Glimmer.Spec
