import Glimmer.Grammar
import Glimmer.Delimiter

namespace Glimmer
open Kaze

/-- No history for routed bodies or for value text. Only an undecided
delimiter, a routing candidate, or a not-yet-complete tag/header is held. -/
inductive Reader where
  | header (origin : Origin) (raw : String)
  | body (channel : Channel) (held : Buffer.Route)
  | tag (expect : Expect) (raw : String)
  | value (held : Word)
  | done (info : Exit)
  deriving Inhabited

namespace Reader

def start : Reader := .header .initial ""

def beginZone : Zone → Reader
  | .header o => .header o ""
  | .body ch => .body ch Buffer.empty
  | .tag e => .tag e ""
  | .value => .value []

def jump : Next × List Item → Reader × List Item
  | (.enter z, out) => (beginZone z, out)
  | (.halt x, out) => (.done x, out)

def position : Reader → Zone
  | .header o _ => .header o
  | .body ch _ => .body ch
  | .tag e _ => .tag e
  | .value _ => .value
  | .done info => info.zone

def pending : Reader → String
  | .header _ s | .tag _ s => s
  | .body _ h => h.val
  | .value w => String.ofList w
  | .done _ => ""

def terminal : Reader → Option Exit
  | .done info => some info
  | _ => none

def tagChar (e : Expect) (s : String) (c : Char) : Reader × List Item :=
  if s.isEmpty && Kaze.jsonWhitespace c then (.tag e "", [])
  else if s.isEmpty && c != '<' then jump (Grammar.failAt (.tag e) .invalidTag)
  else if c = '>' then
    match Grammar.tag e s with
    | some p => (beginZone p.1, p.2)
    | none => jump (Grammar.failAt (.tag e) .invalidTag (s.length + 1))
  else (.tag e (s.push c), [])

@[inline] def valueChar (w : Word) (c : Char) : Reader × List Item :=
  let (s, tail) := Buffer.value w c
  let out := Grammar.write s
  if tail == paramEnd then
    (.tag .parameter "", out ++ [.endParam false])
  else if tail == shortEnd || tail == invokeEnd then
    (.tag .nextInvoke "", out ++ [.endParam true, .endInvoke])
  else (.value tail, out)

@[inline] def step : Rule Reader Glyph Item
  | .done info, _ => (.done info, [])
  | .header o s, .char c => (.header o (s.push c), [])
  | .body ch h, .char c =>
    let (s, rest) := Buffer.body h c
    (.body ch rest, Grammar.say ch s)
  | .tag e s, .char c => tagChar e s c
  | .value w, .char c => valueChar w c
  | s, .ctrl c => jump (Grammar.control s.position s.pending c)
  | s, .shortUtf8 r n => jump (Grammar.finish s.position s.pending r n)
  | s, .badUtf8 => jump (Grammar.failAt s.position .invalidUtf8 s.pending.length)

end Reader
end Glimmer
