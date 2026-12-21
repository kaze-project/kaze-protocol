import Kaze.Text

/-!
A total recognizer for JSON values. It only needs to classify the
outer constructor. Retain number lexemes including exponents and decimal
zeros. No conversion to machine numbers, no recursion on nesting depth.
-/
namespace Glimmer

inductive Kind where
  | string | integer | number | boolean | null | object | array
  deriving Repr, BEq, DecidableEq, ReflBEq, LawfulBEq, Inhabited

namespace JsonText

/-- Escape the contents only, with no surrounding quotes. -/
@[inline] def escChar (s : String) (c : Char) : String :=
  match c with
  | '"' => s ++ "\\\""
  | '\\' => s ++ "\\\\"
  | '\n' => s ++ "\\n"
  | '\r' => s ++ "\\r"
  | '\t' => s ++ "\\t"
  | '\x08' => s ++ "\\b"
  | '\x0c' => s ++ "\\f"
  | _ =>
    if c.toNat < 32 then
      ((s ++ "\\u00").push (c.toNat / 16).digitChar).push (c.toNat % 16).digitChar
    else s.push c

def escape (s : String) : String := s.foldl escChar ""
def quote (s : String) : String := "\"" ++ escape s ++ "\""

inductive Container where
  | arr | obj
  deriving Inhabited, Repr, BEq

inductive Escape where
  | normal | slash | hex (left acc : Nat) (low : Bool)
  | lowSlash | lowU
  deriving Inhabited, Repr, BEq

inductive Numeral where
  | minus | zero | whole | point | frac | exp | sign | exponent
  deriving Inhabited, Repr, BEq

def Numeral.accept : Numeral → Bool
  | .zero | .whole | .frac | .exponent => true
  | _ => false

inductive Phase where
  | want | firstElem | firstKey | key | colon | after
  | keyword (rest : List Char)
  | str (key : Bool) (esc : Escape)
  | num (place : Numeral)
  | error
  deriving Inhabited, Repr, BEq

structure Cursor where
  phase : Phase := .want
  stack : List Container := []
  root : Kind := .null
  deriving Inhabited, Repr, BEq

def hexValue? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

def inString (key : Bool) (esc : Escape) (c : Char) : Phase :=
  match esc with
  | .normal =>
    if c = '"' then (if key then .colon else .after)
    else if c = '\\' then .str key .slash
    else if c.toNat < 32 then .error else .str key .normal
  | .slash =>
    match c with
    | 'u' => .str key (.hex 3 0 false)
    | '"' | '\\' | '/' | 'n' | 't' | 'b' | 'r' | 'f' => .str key .normal
    | _ => .error
  | .lowSlash => if c = '\\' then .str key .lowU else .error
  | .lowU => if c = 'u' then .str key (.hex 3 0 true) else .error
  | .hex n acc low =>
    match hexValue? c with
    | none => .error
    | some d =>
      let k := 16 * acc + d
      if n > 0 then .str key (.hex (n-1) k low)
      else if low then
        if 0xdc00 ≤ k && k < 0xe000 then .str key .normal else .error
      else if k < 0xd800 || k ≥ 0xe000 then .str key .normal
      else if k < 0xdc00 then .str key .lowSlash
      else .error

namespace Cursor

def fail : Cursor := { phase := .error }

@[inline] def mark (s : Cursor) (t : Kind) (p : Phase) : Cursor :=
  { s with phase := p, root := if s.stack.isEmpty then t else s.root }

def openValue (s : Cursor) (c : Char) : Cursor :=
  match c with
  | '{' => { s.mark .object .firstKey with stack := .obj :: s.stack }
  | '[' => { s.mark .array .firstElem with stack := .arr :: s.stack }
  | '"' => s.mark .string (.str false .normal)
  | 'n' => s.mark .null (.keyword ['u','l','l'])
  | 't' => s.mark .boolean (.keyword ['r','u','e'])
  | 'f' => s.mark .boolean (.keyword ['a','l','s','e'])
  | '-' => s.mark .integer (.num .minus)
  | '0' => s.mark .integer (.num .zero)
  | _ => if c.isDigit then s.mark .integer (.num .whole) else fail

def afterValue (s : Cursor) (c : Char) : Cursor :=
  if Kaze.jsonWhitespace c then { s with phase := .after }
  else
    match s.stack, c with
    | .arr :: ps, ']' | .obj :: ps, '}' => { s with phase := .after, stack := ps }
    | .arr :: _, ',' => { s with phase := .want }
    | .obj :: _, ',' => { s with phase := .key }
    | _, _ => fail

def inNumber (s : Cursor) (p : Numeral) (c : Char) : Cursor :=
  if c.isDigit then
    match p with
    | .minus => { s with phase := .num (if c = '0' then .zero else .whole) }
    | .zero => fail
    | .whole => s
    | .point | .frac => { s with phase := .num .frac }
    | .exp | .sign | .exponent => { s with phase := .num .exponent }
  else if c == '.' && (p == .zero || p == .whole) then s.mark .number (.num .point)
  else if (c == 'e' || c == 'E') && (p == .zero || p == .whole || p == .frac) then
    s.mark .number (.num .exp)
  else if (c == '+' || c == '-') && p == .exp then { s with phase := .num .sign }
  else if p.accept then s.afterValue c
  else fail

def step (s : Cursor) (c : Char) : Cursor :=
  match s.phase with
  | .error => fail
  | .str key esc => { s with phase := inString key esc c }
  | .num n => s.inNumber n c
  | .keyword (x :: xs) =>
    if c = x then { s with phase := if xs.isEmpty then .after else .keyword xs } else fail
  | .keyword [] => fail
  | .after => s.afterValue c
  | .want => if Kaze.jsonWhitespace c then s else s.openValue c
  | .firstElem =>
    if Kaze.jsonWhitespace c then s else if c = ']' then s.afterValue c else s.openValue c
  | .firstKey =>
    if Kaze.jsonWhitespace c then s else if c = '}' then s.afterValue c
    else if c = '"' then { s with phase := .str true .normal } else fail
  | .key =>
    if Kaze.jsonWhitespace c then s else if c = '"' then { s with phase := .str true .normal } else fail
  | .colon =>
    if Kaze.jsonWhitespace c then s else if c = ':' then { s with phase := .want } else fail

def finish (s : Cursor) : Option Kind :=
  if !s.stack.isEmpty then none
  else
    match s.phase with
    | .after => some s.root
    | .num n => if n.accept then some s.root else none
    | _ => none

def run (s : Cursor) (input : String) := input.foldl step s

def dead (s : Cursor) : Bool :=
  match s.phase with
  | .error => true
  | _ => false

end Cursor

/-- Recognize exactly one JSON value, surrounded by optional JSON whitespace.
`integer` means a number without a decimal point or exponent. -/
def classify (s : String) : Option Kind := (s.foldl Cursor.step {}).finish

end JsonText
end Glimmer
