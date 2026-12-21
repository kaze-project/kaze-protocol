import DeepSeek.Spec

/-!
The transcript of a document is the sequence of grammatical items that
would spell it out, irrespective of a tool registry. Keep every opening
and closing tag, every original flag, even discarded duplicates, and the
exact scalar values. Only the packaging of adjacent text is forgotten.
-/
namespace DeepSeek

def Item.symbols : Item → List Item
  | .text ch s => s.toList.map (fun c => .text ch (String.singleton c))
  | .data s => s.toList.map (fun c => .data (String.singleton c))
  | t => [t]

namespace Spec
open Kaze

def Parameter.partialItems (p : Parameter) : List Item :=
  .parameter p.key p.flag :: (Item.data p.raw).symbols

def Parameter.items (p : Parameter) : List Item := p.partialItems ++ [.endParameter]

def Invocation.partialItems (inv : Invocation) : List Item :=
  .invoke inv.name :: inv.parameters.flatMap Parameter.items

def Invocation.items (inv : Invocation) : List Item := inv.partialItems ++ [.endInvoke]

def Current.items : Current → List Item
  | .gap => []
  | .call inv => inv.partialItems
  | .value inv p => inv.partialItems ++ p.partialItems

def Document.transcript (d : Document) : List Item :=
  (Item.text .reasoning d.reasoning).symbols ++ (Item.text .content d.content).symbols ++
    d.archive.flatMap Invocation.items ++ d.current.items ++
    (if d.sealedCount = 0 then [] else [.endBlock])

/-- The grammatical input to the tool layer. No registry or JSON encoding
decisions participate in its interpretation. -/
def syntaxItems (v : Vocab) (m : Mode) (xs : List TokenId) (e : Option End) : List Item :=
  let glyphs := (Rule.trace utf8 [] (expand v xs ++ terminate e)).2
  (Rule.trace read (start m) glyphs).2.flatMap Item.symbols

end Spec
end DeepSeek

namespace DeepSeek

def Item.invokeName? : Item → Option String
  | .invoke name => some name
  | _ => none

def Item.endsCall : Item → Bool
  | .endInvoke => true
  | _ => false

end DeepSeek
