import DeepSeek.Grammar

/-!
Finite-word semantics. Each span remembers its entire input. Recompute the
longest possibly significant suffix of the whole span at each observation.
This deliberately does not implement a bounded rolling window.
-/
namespace DeepSeek.Spec
open Kaze
open Grammar

/-- Split into irrevocable literal data and the longest delimiter candidate. -/
def cut (k : Span) : Word → Word × Word
  | [] => ([], [])
  | a :: xs =>
    if k.candidate (a :: xs) then ([], a :: xs)
    else let t := cut k xs; (a :: t.1, t.2)

inductive Scan where
  | thinking
  | history (k : Span) (all : Word)
  | tag (e : Expect) (partialTag : Tag)
  | afterBlock
  | done (info : Exit)
  deriving Inhabited, Repr

def start : Mode → Scan
  | .thinking => .thinking
  | .chat => .history .content []

def Scan.position : Scan → Zone
  | .thinking => .thinking
  | .history k _ => k.zone
  | .tag e _ => .tag e
  | .afterBlock => .afterBlock
  | .done i => i.zone

def Scan.held : Scan → Word
  | .history k xs => (cut k xs).2
  | _ => []

def Scan.size : Scan → Nat
  | .history k xs => (cut k xs).2.length
  | .tag _ t => t.size
  | .done i => i.heldAtoms
  | _ => 0

def Scan.terminal : Scan → Option Exit
  | .done i => some i
  | _ => none

def extend (k : Span) (xs : Word) (a : Atom) : Scan × List Item :=
  let w := xs ++ [a]
  let split := cut k w
  let newly := split.1.drop (cut k xs).1.length
  let out := k.send (spell newly)
  if k.matched split.2 then (.tag k.boundary.1 .gap, out ++ k.boundary.2)
  else (.history k w, out)

def production (e : Expect) (t : Tag) : Production → Scan × List Item
  | .more u => (.tag e u, [])
  | .invoke n => (.tag .parameter .gap, [.invoke n])
  | .parameter k f => (.history .value [], [.parameter k f])
  | .endInvoke => (.tag .nextInvoke .gap, [.endInvoke])
  | .endBlock => (.afterBlock, [.endBlock])
  | .invalid => (.done (error (.tag e) (t.size+1) .invalidTag), [])

/-- Total semantics including missing boundaries, errors and early termination. -/
def read : Rule Scan Glyph Item
  | .done i, _ => (.done i, [])
  | s, .badUtf8 => (.done (error s.position s.size .invalidUtf8), [])
  | s, .invalid i => (.done (error s.position s.size (.invalidToken i)), [])
  | s, .finish r n => (stop s.position s.held s.size r n).map .done id
  | .thinking, .atom (.marker .endThink) => (.history .content [], [])
  | .thinking, .atom (.marker .think) => (.thinking, [])
  | .thinking, .atom a => (.thinking, [.text .reasoning a.text])
  | .history .content xs, .atom (.marker .think)
  | .history .content xs, .atom (.marker .endThink) =>
    (.done (error .content (cut .content xs).2.length .unexpectedThinkingMarker), [])
  | .history k xs, .atom a => extend k xs a
  | .tag e t, .atom a => production e t (Grammar.tag e t a)
  | .afterBlock, .atom _ => (.done (error .afterBlock 0 .trailingContent), [])

end DeepSeek.Spec
