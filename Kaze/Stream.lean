/-!
Finite transductions. `trace` is a list denotation, independent of any
accumulator. `push` is the forward, sink-passing implementation. A sink can
itself be another transducer. The connection is proved in Proof/Stream.
-/
namespace Kaze

abbrev Rule (S I O : Type) := S → I → S × List O
abbrev Sink (A I : Type) := A → I → A

namespace Rule
variable {S I O A : Type}

/-- Semantics of a derivation over a finite word, in input order. -/
def trace (r : Rule S I O) (s : S) : List I → S × List O
  | [] => (s, [])
  | x :: xs =>
    let (t, os) := r s x
    let (u, ot) := trace r t xs
    (u, os ++ ot)

/-- Thread a downstream consumer without accumulating the intermediate word. -/
@[inline] def push (r : Rule S I O) (k : Sink A O) (p : S × A) (i : I) : S × A :=
  let (s, a) := p
  let (t, os) := r s i
  (t, os.foldl k a)

end Rule
end Kaze
