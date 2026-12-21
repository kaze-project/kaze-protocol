import Glm53.Spec.Arguments

namespace Glm53.Spec

/-- Full text projections and all structurally closed calls, in order. -/
structure History where
  reasoning : String := ""
  content : String := ""
  calls : List Invocation := []
  deriving Inhabited, Repr

abbrev Stage := Mode Invocation Argument

structure Document where
  history : History := {}
  stage : Stage := .body .reasoning
  halt : Option Halt := none
  deriving Inhabited, Repr

namespace History

def append (h : History) (ch : Channel) (s : String) : History :=
  match ch with
  | .reasoning => {h with reasoning := h.reasoning ++ s}
  | .content => {h with content := h.content ++ s}

def close (h : History) (c : Invocation) : History := {h with calls := h.calls ++ [c]}

def output (h : History) (ts : Tools) : Output :=
  ⟨h.reasoning, h.content, (h.calls.mapIdx fun n c => c.closed ts n).toArray⟩

end History

namespace Document

/-- At most one partially read call can exist. An unfinished name is
represented by the pending name, before any name has been published. -/
def current (d : Document) (ts : Tools) : Option Call :=
  let n := d.history.calls.length
  match d.stage with
  | .arguments c | .key c _ | .beforeValue c _ => some (c.snapshot ts n)
  | .value c f => some (c.live ts n f)
  | _ => none

def output (d : Document) (ts : Tools) : Output :=
  let o := d.history.output ts
  match d.current ts with
  | some c => {o with calls := o.calls.push c}
  | none => o

def status (d : Document) (n : Nat) : Status :=
  d.stage.status d.history.calls.length d.halt n

def result (d : Document) (ts : Tools) (n : Nat) : Result :=
  ⟨d.output ts, d.status n⟩

end Document
end Glm53.Spec
