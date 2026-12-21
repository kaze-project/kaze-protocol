import Kimi.Event

namespace Kimi

/-- Status of the enclosing generation. 'closed' counts structural call
closes. Each closed call has its own distinct argument validity status. -/
structure Status extends Exit where
  terminal : Bool
  closed : Nat
  current : Option Nat
  deriving Inhabited, BEq, Repr

structure Call where
  index : Nat
  info : CallInfo
  arguments : String := ""
  closed : Bool := false
  problem : Option Problem := none
  deriving Inhabited, BEq, Repr

namespace Call

def complete (c : Call) := c.closed && c.problem.isNone

def indexMatches (c : Call) := c.info.wireIndex == some (toString (c.index + 1))

/-- A candidate for the service's schema and authorization checks. -/
def candidate (c : Call) := c.complete && c.info.registered && c.indexMatches

def record (c : Call) (e : Event) : Call :=
  if c.closed then c
  else
    let next := {c with arguments := c.arguments ++ e.arguments}
    match e with
    | .beginValue _ (.field key _) _ dup =>
      {next with problem := Problem.key c.problem key dup}
    | .endValue _ src actual =>
      {next with problem := Problem.value c.problem src actual}
    | .close _ _ problem => {next with closed := true, problem := c.problem <|> problem}
    | _ => next

end Call

/-- Optional collector. A streaming consumer can discard each array of
events and keep only the parser. -/
structure Output where
  reasoning : String := ""
  content : String := ""
  calls : Array Call := #[]
  sealedCount : Nat := 0
  deriving Inhabited, BEq, Repr

namespace Output

def add (o : Output) (e : Event) : Output :=
  match e with
  | .text .reasoning s => {o with reasoning := o.reasoning ++ s}
  | .text .response s => {o with content := o.content ++ s}
  | .start i info => {o with calls := o.calls.push {index := i, info}}
  | .beginValue i .. | .data i .. | .endValue i .. | .close i .. =>
    {o with calls := o.calls.modify i (·.record e)}
  | .seal n => {o with sealedCount := max o.sealedCount n}

def consume (o : Output) (es : Array Event) : Output := es.foldl add o

def blockClosed (o : Output) (i : Nat) : Bool := i < o.sealedCount

end Output

structure Result where
  output : Output
  status : Status
  deriving Inhabited, BEq, Repr

end Kimi
