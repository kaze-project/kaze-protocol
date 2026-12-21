import Kaze.Stream

namespace Glimmer

abbrev Word := List Char

/-- Muse recipient alphabet, including the namespace separator. -/
@[inline] def nameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '-'

/-- Possible left factors of to=NAME, before the MESSAGE token. -/
def routingPrefix : Word → Bool
  | [] | ['t'] | ['t', 'o'] => true
  | 't' :: 'o' :: '=' :: rest => rest.all nameChar
  | _ => false

def paramEnd : Word := "</atem:parameter>".toList
def invokeEnd : Word := "</atem:invoke>".toList
def shortEnd : Word := '\n' :: invokeEnd

/-- Only these markers have structural meaning inside a value. -/
def valuePrefix (w : Word) : Bool :=
  w.isPrefixOf paramEnd || w.isPrefixOf invokeEnd || w.isPrefixOf shortEnd

namespace Spec

/-- Split before the *longest* suffix that is still a possible delimiter. -/
def cut (p : Word → Bool) : Word → Word × Word
  | [] => ([], [])
  | x :: xs =>
    if p (x :: xs) then ([], x :: xs)
    else
      let (out, rest) := cut p xs
      (x :: out, rest)

end Spec
end Glimmer
