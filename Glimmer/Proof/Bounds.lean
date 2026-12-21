import Glimmer.Proof.Value

/-! Lookahead bounds, including malformed input and all terminal states. -/
namespace Glimmer
open Kaze

def Status.Bounded (s : Status) : Prop :=
  s.heldBytes ≤ 3 ∧ (s.zone = .value → s.heldChars ≤ 16)

namespace Spec

private def boundedGlyph : Glyph → Prop
  | .shortUtf8 _ n => n ≤ 3
  | _ => True

private theorem single (s : Utf8) (x : Octet) :
    ∀ g ∈ (Utf8.step s x).2, boundedGlyph g := by
  cases x with
  | ctrl c =>
    cases s <;> cases c <;> simp [Utf8.step, Utf8.reject, Utf8.size, boundedGlyph]
  | byte b =>
    cases s <;> simp only [Utf8.step, Utf8.ingest]
    all_goals repeat' split
    all_goals simp [Utf8.scalar, Utf8.reject, boundedGlyph]

private theorem all_glyphs (s : Utf8) (xs : List Octet) :
    ∀ g ∈ (Rule.trace Utf8.step s xs).2, boundedGlyph g := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    intro g hg
    rw [Rule.trace] at hg
    exact (List.mem_append.mp hg).elim (single s x g) (ih _ g)

private def limit : Scan → Prop
  | .field z xs => z = .value → (cut valuePrefix xs).2.length ≤ 16
  | .done e => e.heldBytes ≤ 3 ∧ (e.zone = .value → e.heldChars ≤ 16)

private theorem go_limit (p : Zone × List Item) : limit (jump (Grammar.go p)).1 := by
  intro _
  exact Nat.zero_le _

private theorem fail_limit (z : Zone) (n : Nat) (h : z = .value → n ≤ 16) (f : Fault) :
    limit (jump (Grammar.failAt z f n)).1 := ⟨Nat.zero_le _, h⟩

private theorem finish_limit (z : Zone) (s : String) (r : End) (n : Nat)
    (bytes : n ≤ 3) (h : z = .value → s.length ≤ 16) :
    limit (jump (Grammar.finish z s r n)).1 := by
  cases z with
  | header =>
    simp only [Grammar.finish]
    repeat' split
    all_goals simp [jump, limit, bytes]
  | value => exact ⟨bytes, h⟩
  | _ => simp [Grammar.finish, jump, limit, bytes]

private theorem control_limit (z : Zone) (s : String) (c : Control)
    (h : z = .value → s.length ≤ 16) : limit (jump (Grammar.control z s c)).1 := by
  cases c with
  | finish r => exact finish_limit z s r _ (by decide) h
  | invalid => exact fail_limit _ _ h _
  | start =>
    cases z with
    | header => simp only [Grammar.control]; split <;> simp [jump, Grammar.failAt, limit]
    | body => simp [Grammar.control, jump, limit]
    | _ => exact fail_limit _ _ h _
  | eom =>
    cases z with
    | body => simp [Grammar.control, jump, limit]
    | _ => exact fail_limit _ _ h _
  | message =>
    cases z with
    | header =>
      simp only [Grammar.control]
      split <;> first | exact go_limit _ | exact fail_limit _ _ h _
    | body =>
      simp only [Grammar.control]
      split
      · exact go_limit _
      · simp [jump, limit]
    | _ => exact fail_limit _ _ h _

private theorem character_limit (z : Zone) (xs : Word) (c : Char) :
    limit (character z xs c).1 := by
  cases z with
  | header | body => simp [character, limit]
  | tag e =>
    simp only [character]
    repeat' split
    all_goals first | exact go_limit _ | simp [jump, Grammar.failAt, limit]
  | value =>
    simp only [character]
    split
    · simp [limit]
    · next h =>
      split
      · simp [limit]
      · exact fun _ => delay_of_not_end h

private theorem step_limit (s : Scan) (g : Glyph) (hs : limit s) (hg : boundedGlyph g) :
    limit (read s g).1 := by
  cases s with
  | done => exact hs
  | field z xs =>
    have h : z = .value → (String.ofList (Scan.pending z xs)).length ≤ 16 := by
      intro e; subst z
      rw [String.length_ofList]
      exact hs rfl
    cases g with
    | char => exact character_limit ..
    | ctrl => exact control_limit _ _ _ h
    | badUtf8 =>
      simp only [String.length_ofList] at h
      exact fail_limit _ _ h .invalidUtf8
    | shortUtf8 => exact finish_limit _ _ _ _ hg h

private theorem trace_limit (s : Scan) (gs : List Glyph) (hs : limit s)
    (h : ∀ g ∈ gs, boundedGlyph g) : limit (Rule.trace read s gs).1 := by
  induction gs generalizing s with
  | nil => exact hs
  | cons g gs ih =>
    exact ih _ (step_limit s g hs (h g (.head _))) (fun x hx => h x (.tail _ hx))

theorem bounded (ts : Tools) (wire : List Octet) : (derive ts wire).status.Bounded := by
  have eq := Utf8.refines.trace_eq .ready wire
  change Prod.map Utf8.pending id _ = Rule.trace utf8 [] wire at eq
  have bytelimit : (Rule.trace utf8 [] wire).1.length ≤ 3 := by
    rw [← eq]
    simp only [Prod.map]
    cases (Rule.trace Utf8.step .ready wire).1 <;> simp [Utf8.pending]
  have glyphs : ∀ g ∈ (Rule.trace utf8 [] wire).2, boundedGlyph g := by
    rw [← eq]
    exact all_glyphs .ready wire
  have h := trace_limit start _ (by simp [limit,start]) glyphs
  simp only [derive, Derivation.status, Status.Bounded]
  generalize Rule.trace read start (Rule.trace utf8 [] wire).2 = y at *
  cases y with
  | mk s items =>
    cases s with
    | done => exact h
    | field z xs =>
      refine ⟨bytelimit,?_⟩
      change z = .value → (Scan.pending z xs).length ≤ 16
      intro e
      subst z
      exact h rfl

end Spec

theorem Parser.lookahead_bound (v : Vocab) (ts : Tools) (chunks : List (Array TokenId))
    (end? : Option End) : ((new v ts).collected chunks end?).status.Bounded := by
  rw [collected_correct]
  exact Spec.bounded ts _

end Glimmer
