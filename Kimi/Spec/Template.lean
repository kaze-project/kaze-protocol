import Kimi.Spec.Structure

/-!
Independent rendering of the assistant part of encoding_k3.py. The input
starts *after* normalization of the arguments. The renderer has already
chosen between typed fields and a verbatim JSON block at this level.
-/
namespace Kimi.Spec

def marker (m : Mark) (s : String) : List Octet :=
  [.ctrl (.tag m)] ++ bytes s ++ [.ctrl .sep]

def opening (s : String) := marker .opening s
def closing (s : String) := marker .closing s

def Field.render (f : Field) : List Octet :=
  opening (fieldHeader f.key f.ty) ++ bytes f.raw ++ closing "argument"

def Args.render : Args → List Octet
  | .fields fs => fs.flatMap Field.render
  | .raw s => opening "json type=\"object\"" ++ bytes s ++ closing "json"

structure Request where
  name : String
  arguments : Args
  deriving Repr, Inhabited

def Request.render (c : Request) (i : Nat) :=
  opening (callHeader c.name (toString (i+1))) ++ c.arguments.render ++ closing "call"

def requests (i : Nat) : List Request → List Octet
  | [] => []
  | c :: cs => c.render i ++ requests (i+1) cs

def toolsSection : List Request → List Octet
  | [] => []
  | c :: cs => opening "tools" ++ requests 0 (c :: cs) ++ closing "tools"

def numbered (i : Nat) : List Request → List (Invocation Args)
  | [] => []
  | c :: cs => ⟨c.name, some (toString (i+1)), c.arguments⟩ :: numbered (i+1) cs

inductive Style where
  | completion
  | unknownPrefill
  | channels
  | message (name : Option String)
  deriving Repr, Inhabited

def messageOpen : Option String → List Octet
  | none => opening "message role=\"assistant\""
  | some n => opening (attr "message role=\"assistant\" name=\"" n)

/-- 'some ""' is an empty structural think channel. 'none' omits it. -/
structure Assistant where
  reasoning : Option String
  content : String
  calls : List Request := []
  deriving Repr, Inhabited

namespace Assistant

def mode (a : Assistant) : Style → Mode
  | .completion => if a.reasoning.isSome then .thinking else .response
  | .unknownPrefill => .auto
  | .channels | .message _ => .tagged

def suffix (a : Assistant) : List Octet :=
  (match a.reasoning with
   | none => []
   | some t => bytes t ++ closing "think" ++ opening "response") ++
    bytes a.content ++ closing "response"

def explicit (a : Assistant) : List Octet :=
  opening (if a.reasoning.isSome then "think" else "response") ++ a.suffix

def channels (a : Assistant) : Style → List Octet
  | .completion | .unknownPrefill => a.suffix
  | .channels => a.explicit
  | .message n => messageOpen n ++ a.explicit

def beforeEnd (a : Assistant) (style : Style) : List Octet :=
  a.channels style ++ toolsSection a.calls ++ closing "message"

def render (a : Assistant) (style : Style) : List Octet :=
  a.beforeEnd style ++ [.ctrl (.finish .eom)]

def Named (a : Assistant) : Prop := ∀ c ∈ a.calls, c.name ≠ ""

/-- Expected public slots are indexed from the original message. Values
and problems are computed from its original whole fields or raw block. -/
def expected (a : Assistant) (ts : Tools) : Output :=
  { reasoning := a.reasoning.getD ""
    content := a.content
    calls := (a.calls.mapIdx fun i c =>
      { index := i
        info := ⟨c.name, some (toString (i+1)), ts.contains c.name⟩
        arguments := c.arguments.text
        closed := true
        problem := c.arguments.problem } : List Call).toArray
    sealedCount := a.calls.length }

def expectedStatus (a : Assistant) (end? : Option End) : Status :=
  {zone := .messageClosed, terminal := end?.isSome, reason := end?,
   closed := a.calls.length, current := none}

end Assistant
end Kimi.Spec
