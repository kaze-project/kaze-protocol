import Kimi.Result

/-!
Whole-value semantics. The specification retains every argument spelling
and uses complete JSON recognition. No parser, cursor, events or delta
concatenation are needed to determine a call's public snapshot.
-/
namespace Kimi.Spec
open Glimmer (Kind)
open Glimmer.JsonText (quote escape classify)

structure Field where
  key : String
  ty : Ty
  raw : String
  deriving Inhabited, Repr

def Field.actual (f : Field) : Option Kind :=
  if f.ty == .string then some .string else classify f.raw

def Field.value (f : Field) : String :=
  if f.ty == .string then quote f.raw else f.raw

def Field.member (f : Field) := quote f.key ++ ":" ++ f.value

structure Check where
  keys : List String := []
  problem : Option Problem := none
  deriving Inhabited, Repr

def Check.enter (a : Check) (key : String) : Check :=
  ⟨a.keys ++ [key], Problem.key a.problem key (a.keys.contains key)⟩

def Check.add (a : Check) (f : Field) : Check :=
  let b := a.enter f.key
  {b with problem := Problem.value b.problem (.field f.key f.ty) f.actual}

def check (fs : List Field) := fs.foldl Check.add {}

def interior (fs : List Field) : String := String.intercalate "," (fs.map Field.member)

def objectText (fs : List Field) : String := "{" ++ interior fs ++ "}"

def unfinished (fs : List Field) : String :=
  if fs.isEmpty then "" else "{" ++ interior fs

/-- The two alternatives in the renderer. No normalization of a nonstring
JSON lexeme, even under very large numbers or nested containers. -/
inductive Args where
  | fields (fs : List Field)
  | raw (s : String)
  deriving Inhabited, Repr

def Args.text : Args → String
  | .fields fs => objectText fs
  | .raw s => s

def Args.problem : Args → Option Problem
  | .fields fs => (check fs).problem
  | .raw s => Problem.value none .json (classify s)

inductive Draft where
  | fields (fs : List Field)
  | field (fs : List Field) (key : String) (ty : Ty) (raw : String)
  | raw (s : String)
  | afterRaw (s : String)
  deriving Inhabited, Repr

/-- Exactly what is available in each possible truncated call. -/
def Draft.text : Draft → String
  | .fields fs => unfinished fs
  | .field fs k ty val =>
    unfinished fs ++ (if fs.isEmpty then "{" else ",") ++ quote k ++ ":" ++
      (if ty == .string then "\"" ++ escape val else val)
  | .raw s | .afterRaw s => s

def Draft.problem : Draft → Option Problem
  | .fields fs => (check fs).problem
  | .field fs key _ _ => ((check fs).enter key).problem
  | .raw _ => none
  | .afterRaw s => (Args.raw s).problem

structure Invocation (B : Type) where
  name : String
  wireIndex : Option String
  body : B
  deriving Inhabited, Repr

def Invocation.info (ts : Tools) (c : Invocation B) : CallInfo :=
  ⟨c.name, c.wireIndex, ts.contains c.name⟩

def closedCall (ts : Tools) (i : Nat) (c : Invocation Args) : Call :=
  ⟨i, c.info ts, c.body.text, true, c.body.problem⟩

def openCall (ts : Tools) (i : Nat) (c : Invocation Draft) : Call :=
  ⟨i, c.info ts, c.body.text, false, c.body.problem⟩

structure Ledger where
  past : List (Invocation Args) := []
  active : Option (Invocation Draft) := none
  sealedCount : Nat := 0
  deriving Inhabited, Repr

def Ledger.slots (l : Ledger) (ts : Tools) : Array Call :=
  let done := (l.past.mapIdx (closedCall ts)).toArray
  match l.active with
  | none => done
  | some c => done.push (openCall ts l.past.length c)

def Ledger.publish (l : Ledger) (ts : Tools) (reasoning content : String) : Output :=
  ⟨reasoning, content, l.slots ts, l.sealedCount⟩

end Kimi.Spec
