import Kimi.Proof.Batch
import Kimi.Proof.Input
import Glimmer.Proof.JsonPrefix

namespace Kimi
open Kaze
variable {A : Type}

private theorem writer_text (ts : Tools) (k : Sink A Event) (h : Compatible k)
    (a : Writer × A) (ch : Channel) (s t : String) :
    let f := Kaze.Rule.push (Writer.step ts) k
    f (f a (.text ch s)) (.text ch t) = f a (.text ch (s ++ t)) := by
  simp only [Kaze.Rule.push, Writer.step, List.foldl_cons, List.foldl_nil]
  exact congrArg (Prod.mk a.1) (h a.2 (.text ch) s t)

private theorem writer_data (ts : Tools) (k : Sink A Event) (h : Compatible k)
    (a : Writer × A) (s t : String) :
    let f := Kaze.Rule.push (Writer.step ts) k
    f (f a (.data s)) (.data t) = f a (.data (s ++ t)) := by
  have e (i : Nat) (b : Bool) (x : A) :
      k (k x (.data i b s)) (.data i b t) = k x (.data i b (s ++ t)) :=
    h x (.data i b) s t
  rcases a with ⟨_ | ⟨n, d⟩, x⟩
  · rfl
  cases d <;> first | rfl | simp [Kaze.Rule.push, Writer.step, e, Writer.advance,
    Glimmer.JsonText.Cursor.run_append] <;> split <;> simp_all

theorem Reader.body_text (z : Zone) (held s : String) :
    Reader.step (.body z held) (.text s) = Reader.span z held s := by
  cases z <;> rfl

private theorem route_say (z : Zone) (ch : Channel) (dest : Zone)
    (e : Grammar.route z = .say ch dest) : Grammar.route dest = .say ch dest := by
  cases z with
  | start m => cases m <;> simp [Grammar.route] at e <;> rcases e with ⟨rfl, rfl⟩ <;> rfl
  | _ => simp [Grammar.route] at e <;> rcases e with ⟨rfl, rfl⟩ <;> rfl

private theorem reader_body (ts : Tools) (k : Sink A Event) (h : Compatible k)
    (a : Writer × A) (z : Zone) (held s t : String) :
    let f := Parser.consume ts k
    f (f (.body z held, a) (.text s)) (.text t) =
      f (.body z held, a) (.text (s ++ t)) := by
  have et := writer_text ts k h a
  have ed := writer_data ts k h a
  let g := Kaze.Rule.push (Writer.step ts) k
  change Kaze.Rule.push Reader.step g
    (Kaze.Rule.push Reader.step g (.body z held, a) (.text s)) (.text t) =
    Kaze.Rule.push Reader.step g (.body z held, a) (.text (s ++ t))
  change ∀ ch s t, g (g a (.text ch s)) (.text ch t) = g a (.text ch (s ++ t)) at et
  change ∀ s t, g (g a (.data s)) (.data t) = g a (.data (s ++ t)) at ed
  cases e : Grammar.route z with
  | say ch dest =>
    simp [Kaze.Rule.push, Reader.body_text, Reader.span, e, route_say z ch dest e, et]
  | whitespace =>
    simp only [Kaze.Rule.push, Reader.body_text, Reader.span, e, String.toList_append,
      List.all_append, Bool.and_eq_true]
    by_cases ws : s.toList.all Kaze.jsonWhitespace = true
    · simp [ws, Reader.body_text, Reader.span, e]
    · simp [ws, Reader.fail, Reader.step]
  | _ => simp [Kaze.Rule.push, Reader.body_text, Reader.span, e, ed, String.append_assoc]

theorem Parser.consume_joins (ts : Tools) (k : Sink A Event) (h : Compatible k) :
    Decode.Joins (consume ts k) := by
  rintro ⟨p, a⟩ s t _ _
  cases p with
  | done => rfl
  | body => exact reader_body ts k h a _ _ _ _
  | header => simp [consume, Kaze.Rule.push, Reader.step, String.append_assoc]

end Kimi
