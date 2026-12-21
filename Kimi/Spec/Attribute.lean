import Kimi.Tag

namespace Kimi.Spec

def attrChar : Char → List Char
  | '&' => "&amp;".toList
  | '"' => "&quot;".toList
  | c => [c]

def escapeAttr (s : String) := String.ofList (s.toList.flatMap attrChar)

def attr (head value : String) := head ++ escapeAttr value ++ "\""

def callHeader (name index : String) :=
  attr "call tool=\"" name ++ attr " index=\"" index

def fieldHeader (key : String) (ty : Ty) :=
  attr "argument key=\"" key ++ attr " type=\"" ty.name

end Kimi.Spec
