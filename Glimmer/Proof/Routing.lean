import Glimmer.Proof.Count

namespace Glimmer
open Kaze

namespace View

@[simp] theorem collect_nil (v : View) : v.collect [] = "" := by simp [collect, String.join_nil]

@[simp] theorem collect_cons (v : View) (x : Item) (xs : List Item) :
    v.collect (x :: xs) = v.piece x ++ v.collect xs := by simp [collect, String.join_cons]

theorem collect_append (v : View) (xs ys : List Item) :
    v.collect (xs ++ ys) = v.collect xs ++ v.collect ys := by simp [collect, String.join_append]

@[simp] theorem select_empty (v : View) (ch : Channel) : v.select ch "" = "" := by simp [select]

theorem select_append (v : View) (ch : Channel) (a b : String) :
    v.select ch (a ++ b) = v.select ch a ++ v.select ch b := by unfold select; split <;> simp

theorem collect_say (v : View) (ch : Channel) (s : String) :
    v.collect (Grammar.say ch s) = v.select ch s := by
  by_cases e : s.isEmpty = true
  · simp [String.isEmpty_iff.mp e, Grammar.say]
  cases ch <;> cases v <;> simp [Grammar.say, e, select, accept] <;> rfl

private theorem put_text (v : View) (o : Output) (c : Channel) (s : String) :
    v.get (o.add (.text c s)) = v.get o ++ v.piece (.text c s) := by
  cases c <;> cases v <;> simp [get, Output.add, Output.addText, piece, select, accept]

private theorem put (v : View) (ts : Tools) (w : Spec.Writer) (o : Output) (x : Item) :
    v.get ((Spec.emit ts w x).2.foldl Output.add o) = v.get o ++ v.piece x := by
  cases w with
  | between =>
    cases x with
    | text => exact put_text ..
    | _ => cases v <;> simp [Spec.emit, Output.add, piece, get]
  | call _ _ _ _ f =>
    cases x with
    | text => exact put_text ..
    | param =>
      simp only [Spec.emit]
      split <;> cases v <;> simp [Output.add, piece, get]
    | data =>
      cases f with
      | none => cases v <;> simp [Spec.emit, piece, get]
      | some =>
        simp only [Spec.emit, Spec.Field.events]
        split
        · cases v <;> simp [Output.add, piece, get]
        · split <;> cases v <;> simp [Output.add, piece, get]
    | endParam => cases f <;> cases v <;>
        simp [Spec.emit, Output.add, Spec.endField, piece, get]
    | _ => cases v <;> simp [Spec.emit, Output.add, piece, get]

theorem written_text (v : View) (ts : Tools) (w : Spec.Writer) (o : Output) (xs : List Item) :
    v.get ((Rule.trace (Spec.emit ts) w xs).2.foldl Output.add o) = v.get o ++ v.collect xs := by
  induction xs generalizing w o with
  | nil => simp
  | cons x xs ih => simp only [Rule.trace, List.foldl_append, ih, put, collect_cons, String.append_assoc]

end View

namespace Spec

theorem projected (k : View) (ts : Tools) (bytes : List Octet) :
    k.get (derive ts bytes).result.output =
      k.collect (Rule.trace read start (Rule.trace utf8 [] bytes).2).2 := by
  simp only [Derivation.result, derive, View.written_text]
  cases k <;> exact String.empty_append

def released (p : Word → Bool) (xs : Word) := String.ofList (cut p xs).1

theorem released_push (p : Word → Bool) (h : LeftClosed p) (xs : Word) (c : Char) :
    released p (xs ++ [c]) = released p xs ++ newly p xs c := by
  simp [released, newly, cut_append p h xs [c]]

theorem restored (p : Word → Bool) (xs : Word) :
    released p xs ++ String.ofList (cut p xs).2 = String.ofList xs := by
  rw [released, ← String.ofList_append, cut_join]

theorem say_opens (ch : Channel) (s : String) : (Grammar.say ch s).countP opens = 0 := by
  unfold Grammar.say; split <;> rfl

/-- In a routed body, only the maximal still-ambiguous suffix is delayed.
Even arbitrary ATEM syntax in the body cannot introduce a call. -/
theorem body_prefix (k : View) (ch : Channel) (xs ys : Word) :
    let r := Rule.trace read (.field (.body ch) xs) (ys.map Glyph.char)
    r.1 = .field (.body ch) (xs ++ ys) ∧ r.2.countP opens = 0 ∧
    k.select ch (released routingPrefix xs) ++ k.collect r.2 =
      k.select ch (released routingPrefix (xs ++ ys)) := by
  induction ys generalizing xs with
  | nil => simp
  | cons c ys ih =>
    have h := ih (xs ++ [c])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h
    simp only [List.map_cons, Rule.trace, read, character, h.1, List.countP_append,
      say_opens, h.2.1, View.collect_append, View.collect_say, true_and]
    rw [released_push _ routing_closed, View.select_append] at h
    simpa [String.append_assoc] using h.2.2

/-- EOS or explicit finish releases the final pending routing candidate.
In particular, a literal `to=...` at the very end is never lost. -/
theorem body_exact (k : View) (ch : Channel) (xs : Word) (r : End) :
    let y := Rule.trace read (.field (.body ch) [])
      (xs.map Glyph.char ++ [.ctrl (.finish r)])
    k.collect y.2 = k.select ch (String.ofList xs) ∧ y.2.countP opens = 0 := by
  have h := body_prefix k ch [] xs
  simp only [List.nil_append] at h
  have hx : released routingPrefix [] = "" := rfl
  simp only [hx, View.select_empty, String.empty_append] at h
  rw [Rule.trace_append]
  simp only [h.1, Rule.trace, read, Scan.pending, Grammar.control, Grammar.finish, jump,
    List.append_nil, View.collect_append, View.collect_say, h.2.2, ← View.select_append,
    restored, List.countP_append, h.2.1, say_opens, and_self]

theorem header_exact (o : Origin) (xs ys : Word) :
    Rule.trace read (.field (.header o) xs) (ys.map Glyph.char) =
      (.field (.header o) (xs ++ ys), []) := by
  induction ys generalizing xs with
  | nil => simp
  | cons c ys ih => simp [Rule.trace, read, character, ih]

end Spec

theorem Parser.projected (v : Vocab) (ts : Tools) (chunks : List (Array TokenId)) (e : Option End)
    (k : View) :
    k.get ((new v ts).collected chunks e).output = k.collect (Spec.items v (flatten chunks) e) := by
  rw [collected_correct]
  exact Spec.projected _ _ _

end Glimmer
