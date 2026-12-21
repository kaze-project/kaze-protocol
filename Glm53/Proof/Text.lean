import Glm53.Proof.Streaming

namespace Glm53

def Event.selected (ch : Channel) : Event → Option String
  | .text c s => if c = ch then some s else none
  | _ => none

def Output.channel (o : Output) : Channel → String
  | .reasoning => o.reasoning
  | .content => o.content

theorem Output.join_channel (o : Output) (ch : Channel) (es : List Event) :
    (es.foldl add o).channel ch =
      o.channel ch ++ String.join (es.filterMap (Event.selected ch)) := by
  induction es generalizing o with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons,ih]
    cases e with
    | text c =>
      cases c <;> cases ch <;>
        simp [Event.selected,add,channel,String.join_cons,String.append_assoc]
    | _ => cases ch <;> simp [List.filterMap_cons,Event.selected,add,channel]

/-- An event-only reader can append the text of just its selected channel.
Neither preview data nor any structural event can enter that channel. -/
theorem Parser.text_delivery (v : Vocab) (ts : Tools) (xs : List (Array TokenId))
    (e : Option End) (ch : Channel) :
    String.join (((new v ts).deliver xs e).2.toList.filterMap (Event.selected ch)) =
      ((new v ts).collected xs e).output.channel ch := by
  simp only [collected,Output.consume,← Array.foldl_toList,Output.join_channel]
  cases ch <;> simp [Output.channel]

end Glm53
