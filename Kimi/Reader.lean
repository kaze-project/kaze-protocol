import Kimi.Grammar

namespace Kimi

/-- At most the current header is buffered in a known starting mode.
Only an unknown prompt boundary can additionally retain leading text. -/
inductive Reader where
  | body (z : Zone) (held : String := "")
  | header (z : Zone) (held : String) (m : Mark) (s : String)
  | done (info : Exit)
  deriving Inhabited, Repr

namespace Reader

def start (mode : Mode) := body (.start mode) ""

def position : Reader → Exit
  | .body z held => {zone := z, unresolved := held.length}
  | .header z held m s =>
    {zone := z, unresolved := held.length, tag := some m, heldChars := s.length}
  | .done x => x

def terminal : Reader → Bool
  | .done _ => true
  | _ => false

abbrev Step := Reader × List Item

def fail (p : Reader) (f : Fault) : Step :=
  (.done {p.position with fault := some f}, [])

def finish (p : Reader) (r : End) (n : Nat) : Step :=
  let x := p.position
  let fault := if n > 0 then some Fault.incompleteUtf8
    else if x.tag.isSome then some .incompleteTag else Grammar.atEnd x.zone
  (.done {x with fault, reason := some r, heldBytes := n}, [])

@[inline] def span (z : Zone) (held s : String) : Step :=
  match Grammar.route z with
  | .say ch dest => (.body dest held, [.text ch s])
  | .value => (.body z held, [.data s])
  | .hold => (.body z (held ++ s), [])
  | .ignore => (.body z held, [])
  | .whitespace =>
    if s.toList.all Kaze.jsonWhitespace then (.body z held, [])
    else fail (.body z held) .unexpectedText

def delimiter (z : Zone) (held : String) (m : Mark) (s : String) : Step :=
  match Grammar.tag z held m s with
  | some (next, items) => (.body next "", items)
  | none => fail (.header z held m s) .invalidTag

/-- Discard leaked output after the closing message, still observing the
actual end reason. A stop or error is absorbing. -/
def step : Kaze.Rule Reader Part Item
  | .done x, _ => (.done x, [])
  | .body .messageClosed h, .ctrl (.finish r)
  | .body .messageClosed h, .shortUtf8 r _ => finish (.body .messageClosed h) r 0
  | .body .messageClosed h, _ => (.body .messageClosed h, [])
  | p, .badUtf8 => fail p .invalidUtf8
  | p, .shortUtf8 r n => finish p r n
  | p, .ctrl (.finish r) => finish p r 0
  | p, .ctrl (.invalid i) => fail p (.invalidToken i)
  | .body z h, .text s => span z h s
  | .body z h, .ctrl (.tag m) => (.header z h m "", [])
  | .header z h m s, .text t => (.header z h m (s ++ t), [])
  | .header z h m s, .ctrl .sep => delimiter z h m s
  | p, _ => fail p .unexpectedControl

end Reader
end Kimi
