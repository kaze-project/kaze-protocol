import Glm53.Spec.Input
import Glm53.Spec.Protocol

namespace Glm53.Spec

structure Derivation where
  pending : List UInt8
  document : Document
  events : List Event

/-- First decode the complete word, then derive a document from its grammar. -/
def derive (ts : Tools) (wire : List Octet) : Derivation :=
  let cs := Kaze.Rule.trace unicode [] wire
  let doc := Kaze.Rule.trace (read ts) {} cs.2
  ⟨cs.1, doc.1, doc.2⟩

/-- With no external end, the (possibly empty) list is a live prefix. -/
def run (v : Vocab) (ts : Tools) (ids : List TokenId) (e : Option End) : Derivation :=
  derive ts (expand v ids ++ ending e)

/-- In particular, no event log is replayed to compute the expected answer. -/
def meaning (v : Vocab) (ts : Tools) (ids : List TokenId) (e : Option End) : Result :=
  let d := run v ts ids e
  d.document.result ts d.pending.length

end Glm53.Spec
