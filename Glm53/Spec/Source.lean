import Glm53.Spec.Document

/-!
A relational grammar of source spans. These productions mention neither
reader transitions, parser buffers, output events, nor JSON handling.
They describe the physical origin and order of the fields, independently
of the schema interpretation that follows.
-/
namespace Glm53.Spec.Source

abbrev Word := List Glyph

/-- An unescaped payload ends at the first dedicated closing token of
its own kind. All other dedicated tags retain their spelling. -/
inductive Literal (delimiter : Tag) : String → Word → Prop where
  | empty : Literal delimiter "" []
  | char {s xs x} : Literal delimiter s xs →
      Literal delimiter (s ++ String.singleton x) (xs ++ [.char x])
  | tag {s xs t} : Literal delimiter s xs → t ≠ delimiter →
      Literal delimiter (s ++ t.text) (xs ++ [.tag t])

inductive Spaces : Word → Prop where
  | empty : Spaces []
  | add {xs x} : Spaces xs → ws x → Spaces (xs ++ [.char x])

inductive Name : String → Word → Prop where
  | start : Name "" [.tag .call]
  | space {xs x} : Name "" xs → ws x → Name "" (xs ++ [.char x])
  | char {s xs x} : Name s xs → ¬ws x → x ≠ '<' →
      Name (s ++ String.singleton x) (xs ++ [.char x])

def keyPart (xs k : Word) : Word := xs ++ [.tag .key] ++ k
def header (xs k sep : Word) : Word := keyPart xs k ++ [.tag .endKey] ++ sep
def field (xs k sep v : Word) : Word := header xs k sep ++ [.tag .value] ++ v

/-- A named call up to a boundary at which it could be closed. -/
inductive Open : Invocation → Word → Prop where
  | named {s xs} : Name s xs → s ≠ "" → Open ⟨s,[]⟩ xs
  | space {c xs x} : Open c xs → ws x → Open c (xs ++ [.char x])
  | argument {c xs k sep v key raw} : Open c xs →
      Literal .endKey key k → Spaces sep → Literal .endValue raw v →
      Open ⟨c.name,c.fields ++ [⟨key,raw⟩]⟩ (field xs k sep v ++ [.tag .endValue])

/-- The prompt has already opened reasoning. Body excludes the tool
opener, which can follow either channel. -/
inductive Body : Channel → History → Word → Prop where
  | empty : Body .reasoning {} []
  | think {ch h xs} : Body ch h xs → Body .reasoning h (xs ++ [.tag .think])
  | answer {ch h xs} : Body ch h xs → Body .content h (xs ++ [.tag .endThink])
  | char {ch h xs x} : Body ch h xs →
      Body ch (h.append ch (String.singleton x)) (xs ++ [.char x])
  | tag {ch h xs t} : Body ch h xs → t ≠ .think → t ≠ .endThink → t ≠ .call →
      Body ch (h.append ch t.text) (xs ++ [.tag t])

/-- A body followed by zero or more completely delimited calls. -/
inductive Prior : History → Word → Prop where
  | first {ch h xs} : Body ch h xs → Prior h xs
  | call {h c xs ys} : Prior h xs → Open c ys →
      Prior (h.close c) (xs ++ ys ++ [.tag .endCall])
  | space {h xs x} : Prior h xs → h.calls ≠ [] → ws x → Prior h (xs ++ [.char x])

/-- The complete prefix grammar, including all possible positions of a
cut in the last invocation. -/
inductive Located : History → Stage → Word → Prop where
  | body {ch h xs} : Body ch h xs → Located h (.body ch) xs
  | after {h xs} : Prior h xs → h.calls ≠ [] → Located h .afterCall xs
  | name {h xs s ys} : Prior h xs → Name s ys → Located h (.name s) (xs ++ ys)
  | args {h xs c ys} : Prior h xs → Open c ys → Located h (.arguments c) (xs ++ ys)
  | key {h xs c ys k zs} : Prior h xs → Open c ys → Literal .endKey k zs →
      Located h (.key c k) (xs ++ keyPart ys zs)
  | before {h xs c ys k zs sep} : Prior h xs → Open c ys → Literal .endKey k zs → Spaces sep →
      Located h (.beforeValue c k) (xs ++ header ys zs sep)
  | value {h xs c ys k zs sep raw vs} : Prior h xs → Open c ys → Literal .endKey k zs → Spaces sep →
      Literal .endValue raw vs → Located h (.value c ⟨k,raw⟩) (xs ++ field ys zs sep vs)

/-- Only stops and errors may leave an unprocessed suffix. -/
def Covers (d : Document) (xs : Word) : Prop :=
  ∃ used tail, xs = used ++ tail ∧ (d.halt = none → tail = []) ∧ Located d.history d.stage used

/-- The beginning, contents, and end of the i-th call in a decoded word. -/
def Span (xs : Word) (i : Nat) (a : Invocation) : Prop :=
  ∃ pre middle post h, xs = pre ++ (.tag .call :: middle) ++ [.tag .endCall] ++ post ∧
    Prior h pre ∧ h.calls.length = i ∧ Open a (.tag .call :: middle)

end Glm53.Spec.Source
