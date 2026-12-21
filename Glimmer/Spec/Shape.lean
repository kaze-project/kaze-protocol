import Glimmer.Spec.Arguments
import Glimmer.Spec.Reader

/-!
The item language, independent of the character scanner. A prefix may end
between calls, between the parameters of a call, or inside a raw value.
An incomplete ATEM wrapper is orthogonal to the status of each invoke.
-/
namespace Glimmer.Spec

inductive Slot where
  | outside | params | raw
  deriving Repr, DecidableEq

def slot : Zone → Slot
  | .tag .parameter => .params
  | .value => .raw
  | _ => .outside

def Scan.slot : Scan → Slot
  | .field z _ => Spec.slot z
  | .done x => Spec.slot x.zone

/-- Complete invocations plus non-invocation items. -/
inductive Sequence : List Item → Prop where
  | nil : Sequence []
  | text {xs ch s} : Sequence xs → Sequence (xs ++ [.text ch s])
  | tool {xs r} : Sequence xs → Sequence (xs ++ [.tool r])
  | block {xs} : Sequence xs → Sequence (xs ++ [.endBlock])
  | call {xs name ps} : Sequence xs → Sequence (xs ++ invocation name ps)

def openCall (name : String) (ps : List Parameter) : List Item :=
  .invoke name :: ps.flatMap Parameter.items

def openValue (key : String) (chunks : List String) : List Item :=
  .param key :: chunks.map Item.data

inductive Prefix : Slot → List Item → Prop where
  | outside {xs} : Sequence xs → Prefix .outside xs
  | params {xs name ps} : Sequence xs → Prefix .params (xs ++ openCall name ps)
  | raw {xs name ps key chunks} : Sequence xs →
      Prefix .raw ((xs ++ openCall name ps) ++ openValue key chunks)

end Glimmer.Spec
