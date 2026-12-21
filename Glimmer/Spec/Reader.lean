import Glimmer.Grammar

/-!
Reference semantics for finite words. This intentionally retains *all*
characters of the current field, including already released text. It has no
incremental marker search or output buffers. The production reader is proved
to be a quotient of this semantics in Glimmer.Proof.Reader.
-/
namespace Glimmer.Spec
open Kaze
open Grammar

inductive Scan where
  | field (zone : Zone) (whole : Word)
  | done (info : Exit)
  deriving Repr, BEq

def start : Scan := .field (.header .initial) []

def Scan.pending (z : Zone) (xs : Word) : Word :=
  match z with
  | .body _ => (cut routingPrefix xs).2
  | .value => (cut valuePrefix xs).2
  | _ => xs

/-- A production consumes a field and begins a fresh field. -/
def jump : Next × List Item → Scan × List Item
  | (.enter z, out) => (.field z [], out)
  | (.halt info, out) => (.done info, out)

/-- What has become unambiguous since the previous prefix? -/
def newly (p : Word → Bool) (xs : Word) (c : Char) : String :=
  String.ofList ((cut p (xs ++ [c])).1.drop (cut p xs).1.length)

def character (z : Zone) (xs : Word) (c : Char) : Scan × List Item :=
  let word := xs ++ [c]
  match z with
  | .header _ => (.field z word, [])
  | .body ch => (.field z word, say ch (newly routingPrefix xs c))
  | .tag e =>
    if xs.isEmpty && Kaze.jsonWhitespace c then (.field z [], [])
    else if xs.isEmpty && c != '<' then jump (failAt z .invalidTag)
    else if c = '>' then
      match tag e (String.ofList xs) with
      | some production => jump (go production)
      | none => jump (failAt z .invalidTag word.length)
    else (.field z word, [])
  | .value =>
    let tail := (cut valuePrefix word).2
    let stable := write (newly valuePrefix xs c)
    if tail = paramEnd then
      (.field (.tag .parameter) [], stable ++ [.endParam false])
    else if tail = shortEnd ∨ tail = invokeEnd then
      (.field (.tag .nextInvoke) [], stable ++ [.endParam true, .endInvoke])
    else (.field z word, stable)

/-- Total grammar including premature ends, malformed input and trailing ids. -/
def read : Rule Scan Glyph Item
  | .done info, _ => (.done info, [])
  | .field z xs, .char c => character z xs c
  | .field z xs, .ctrl c => jump (control z (String.ofList (Scan.pending z xs)) c)
  | .field z xs, .shortUtf8 r n =>
    jump (finish z (String.ofList (Scan.pending z xs)) r n)
  | .field z xs, .badUtf8 => jump (failAt z .invalidUtf8 (Scan.pending z xs).length)

end Glimmer.Spec
