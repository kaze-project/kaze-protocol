import DeepSeek.Grammar

namespace DeepSeek
open Kaze
open Grammar

/-- No retained text or parameter bodies. A `span` contains only an
undecided suffix. Between fields `tag` contains at most the current tag. -/
inductive Reader where
  | thinking
  | span (k : Span) (pending : Word)
  | tag (e : Expect) (partialTag : Tag)
  | afterBlock
  | done (info : Exit)
  deriving Inhabited, Repr

namespace Reader

def start : Mode → Reader
  | .thinking => .thinking
  | .chat => .span .content []

def position : Reader → Zone
  | .thinking => .thinking
  | .span k _ => k.zone
  | .tag e _ => .tag e
  | .afterBlock => .afterBlock
  | .done i => i.zone

def held : Reader → Word
  | .span _ w => w
  | _ => []

def size : Reader → Nat
  | .tag _ t => t.size
  | .span _ w => w.length
  | .done i => i.heldAtoms
  | _ => 0

def terminal : Reader → Option Exit
  | .done i => some i
  | _ => none

/-- Search the short pending suffix, appending each impossible start
directly to the committed piece. -/
def seek (k : Span) (out : String) : Word → String × Word
  | [] => (out, [])
  | a :: xs =>
    if k.candidate (a :: xs) then (out, a :: xs)
    else seek k (out ++ a.text) xs

@[inline] def advance (k : Span) (xs : Word) (a : Atom) : String × Word :=
  if xs.isEmpty && a != .char '<' && (k == .value || a != .char '\n') then (a.text, [])
  else seek k "" (xs ++ [a])

@[inline] def consume (k : Span) (xs : Word) (a : Atom) : Reader × List Item :=
  let (s, rest) := advance k xs a
  let out := k.send s
  if k.matched rest then (.tag k.boundary.1 .gap, out ++ k.boundary.2)
  else (.span k rest, out)

def accept (e : Expect) (t : Tag) (a : Atom) : Reader × List Item :=
  match Grammar.tag e t a with
  | .more u => (.tag e u, [])
  | .invoke n => (.tag .parameter .gap, [.invoke n])
  | .parameter k f => (.span .value [], [.parameter k f])
  | .endInvoke => (.tag .nextInvoke .gap, [.endInvoke])
  | .endBlock => (.afterBlock, [.endBlock])
  | .invalid => (.done (error (.tag e) (t.size+1) .invalidTag), [])

@[inline] def step : Rule Reader Glyph Item
  | .done i, _ => (.done i, [])
  | s, .badUtf8 => (.done (error s.position s.size .invalidUtf8), [])
  | s, .invalid i => (.done (error s.position s.size (.invalidToken i)), [])
  | s, .finish r n => (stop s.position s.held s.size r n).map .done id
  | .thinking, .atom (.marker .endThink) => (.span .content [], [])
  | .thinking, .atom (.marker .think) => (.thinking, [])
  | .thinking, .atom a => (.thinking, [.text .reasoning a.text])
  | .span .content xs, .atom (.marker .think)
  | .span .content xs, .atom (.marker .endThink) =>
    (.done (error .content xs.length .unexpectedThinkingMarker), [])
  | .span k xs, .atom a => consume k xs a
  | .tag e t, .atom a => accept e t a
  | .afterBlock, .atom _ => (.done (error .afterBlock 0 .trailingContent), [])

end Reader
end DeepSeek
