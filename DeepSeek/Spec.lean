import DeepSeek.Spec.Checks
import DeepSeek.Spec.Input
import DeepSeek.Spec.Reader
import DeepSeek.Spec.Emit

/-!
Single-turn specification on arbitrary finite token words. Intermediate
words, all raw parameter spellings and failed prefixes are meaningful.
`result` interprets the complete residual document, independently of
the incremental event consumer.
-/
namespace DeepSeek.Spec
open Kaze

structure Derivation where
  bytes : List UInt8
  scan : Scan
  document : Document
  events : List Event

def Derivation.status (d : Derivation) : Status :=
  let t := d.scan.terminal
  { zone := d.scan.position
    terminal := t.isSome
    reason := t.bind (·.reason)
    fault := t.bind (·.fault)
    closed := d.document.archive.length
    current := d.document.currentIndex
    heldAtoms := d.scan.size
    heldBytes := (t.map (·.heldBytes)).getD d.bytes.length }

def Derivation.result (d : Derivation) (ts : Tools) : Result :=
  ⟨d.document.view ts, d.status⟩

def derive (ts : Tools) (m : Mode) (wire : List Octet) : Derivation :=
  let u := Rule.trace utf8 [] wire
  let r := Rule.trace read (start m) u.2
  let w := Rule.trace (emit ts) {} r.2
  ⟨u.1, r.1, w.1, w.2⟩

def run (v : Vocab) (ts : Tools) (m : Mode) (ids : List TokenId) (ending : Option End) : Derivation :=
  derive ts m (expand v ids ++ terminate ending)

end DeepSeek.Spec
