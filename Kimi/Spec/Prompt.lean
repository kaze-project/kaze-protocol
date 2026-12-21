import Kimi.Grammar
import Kimi.Spec.Input

/-! Generation history is context for selecting the initial channel, never
part of the assistant's generated text. The name uses only ordinary ranks.
The official vocabulary has no empty entries, hence even byte-at-a-time
encoding of "response" fits within eight ranks. -/
namespace Kimi.Spec

inductive Spells (v : Vocab) : List TokenId → ByteArray → Prop where
  | nil : Spells v [] ByteArray.empty
  | cons {i : TokenId} {e : Entry} {xs : List TokenId} {bs : ByteArray} :
    v.entry? i = some e → Spells v xs bs → Spells v (i :: xs) (e.bytes ++ bs)

def Prefill (v : Vocab) (prompt : List TokenId) (m : Mode) : Prop :=
  ∃ history name bs, prompt = history ++ (163587 :: name ++ [163589]) ∧
    name.length ≤ 8 ∧ Spells v name bs ∧
    ((m = .thinking ∧ bs = "think".toByteArray) ∨
     (m = .response ∧ bs = "response".toByteArray))

end Kimi.Spec
