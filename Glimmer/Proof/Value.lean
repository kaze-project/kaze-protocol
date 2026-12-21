import Glimmer.Proof.Routing

namespace Glimmer.Spec
open Kaze

theorem SafeValue.left {xs ys : Word} (h : SafeValue (xs ++ ys)) : SafeValue xs :=
  let k := (List.prefix_append xs ys).isInfix
  ⟨fun e => h.1 (e.trans k), fun e => h.2 (e.trans k)⟩

private theorem infix_before {as xs : Word} {c : Char} (h : (as ++ ['>']) <:+: xs ++ [c])
    (hc : c ≠ '>') : as ++ ['>'] <:+: xs := by
  obtain ⟨pre, post, eq⟩ := h
  by_cases e : post = []
  · subst post
    simp only [List.append_nil, ← List.append_assoc] at eq
    obtain ⟨_,eq⟩ := List.append_inj' eq (by simp)
    simp at eq; exact False.elim (hc eq.symm)
  · have h' := congrArg List.dropLast eq
    rw [List.dropLast_append_of_ne_nil e, List.dropLast_concat] at h'
    exact ⟨pre, post.dropLast, h'⟩

theorem SafeValue.push {xs : Word} (h : SafeValue xs) (c : Char) (hc : c ≠ '>') :
    SafeValue (xs ++ [c]) := by
  exact ⟨fun e => h.1 (infix_before (as := "</atem:parameter".toList) e hc),
    fun e => h.2 (infix_before (as := "</atem:invoke".toList) e hc)⟩

theorem SafeValue.append {xs : Word} (h : SafeValue xs) (ys : Word) (hy : '>' ∉ ys) :
    SafeValue (xs ++ ys) := by
  induction ys generalizing xs with
  | nil => simpa
  | cons y ys ih =>
    simp at hy
    simpa using ih (h.push y (Ne.symm hy.1)) hy.2

theorem SafeValue.no_match {xs : Word} (h : SafeValue xs) :
    (cut valuePrefix xs).2 ≠ paramEnd ∧
    ¬ ((cut valuePrefix xs).2 = shortEnd ∨ (cut valuePrefix xs).2 = invokeEnd) := by
  have hf : (cut valuePrefix xs).2 <:+: xs :=
    List.IsSuffix.isInfix ⟨_, cut_join valuePrefix xs⟩
  constructor
  · intro e; rw [e] at hf; exact h.1 hf
  · rintro (e | e)
    · rw [e] at hf
      exact h.2 ((List.suffix_cons '\n' invokeEnd).isInfix.trans hf)
    · rw [e] at hf; exact h.2 hf

theorem cut_close (xs : Word) : cut valuePrefix (xs ++ paramEnd) = (xs, paramEnd) := by
  have h := cut_longest valuePrefix (xs ++ paramEnd) paramEnd (List.suffix_append ..) (by decide)
  have hp := cut_positive valuePrefix rfl (xs ++ paramEnd)
  have le := value_bound _ hp
  have he := h.eq_of_length (Nat.le_antisymm h.length_le le)
  have hj := cut_join valuePrefix (xs ++ paramEnd)
  rw [← he] at hj
  exact Prod.ext (List.append_cancel_right hj) he.symm

theorem delay_of_not_end {xs : Word} (h : (cut valuePrefix xs).2 ≠ paramEnd) :
    (cut valuePrefix xs).2.length ≤ 16 := by
  have p := cut_positive valuePrefix rfl xs
  simp only [valuePrefix, Bool.or_eq_true, List.isPrefixOf_iff_prefix] at p
  rcases p with (p|p)|p
  · have lt := p.length_le
    have n : paramEnd.length = 17 := by decide
    by_cases le : (cut valuePrefix xs).2.length ≤ 16
    · exact le
    exact False.elim (h (p.eq_of_length (by omega)))
  · exact Nat.le_trans p.length_le (by decide)
  · exact Nat.le_trans p.length_le (by decide)

/-- As long as we are still inside a value, fewer than 17 scalars are held. -/
theorem SafeValue.delay {xs : Word} (h : SafeValue xs) : (cut valuePrefix xs).2.length ≤ 16 :=
  delay_of_not_end h.no_match.1

private def chunks (s : String) : List String := if s.isEmpty then [] else [s]

private theorem chunks_join (s : String) : String.join (chunks s) = s := by
  unfold chunks; split
  · next h => simp [String.isEmpty_iff.mp h, String.join_nil]
  · simp [String.join_cons, String.join_nil]

private theorem chunks_map (s : String) : (chunks s).map Item.data = Grammar.write s := by
  unfold chunks Grammar.write; split <;> rfl

theorem value_prefix (xs ys : Word) (h : SafeValue (xs ++ ys)) :
    ∃ parts : List String,
      Rule.trace read (.field .value xs) (ys.map Glyph.char) =
        (.field .value (xs ++ ys), parts.map Item.data) ∧
      released valuePrefix xs ++ String.join parts = released valuePrefix (xs ++ ys) := by
  induction ys generalizing xs with
  | nil => exact ⟨[], by simp, by simp [String.join_nil]⟩
  | cons y ys ih =>
    rw [← List.singleton_append, ← List.append_assoc] at h
    obtain ⟨parts, e, a⟩ := ih _ h
    have ne := h.left.no_match
    refine ⟨chunks (newly valuePrefix xs y) ++ parts, ?_, ?_⟩
    · rw [List.map_cons, Rule.trace]
      simp only [read, character, ite_eq_right ne.1, ite_eq_right ne.2, e,
        List.map_append, chunks_map]
      simp
    · rw [String.join_append, chunks_join, ← String.append_assoc, ← released_push _ value_closed, a]
      simp

/-- A raw, delimiter-free field followed by a complete closer produces
exactly its original contents, including whitespace and partial marker runs. -/
theorem value_exact (xs : Word) (h : SafeValue xs) :
    ∃ parts : List String,
      Rule.trace read (.field .value []) ((xs ++ paramEnd).map Glyph.char) =
        (.field (.tag .parameter) [], parts.map Item.data ++ [.endParam false]) ∧
      String.join parts = String.ofList xs := by
  let pre := xs ++ "</atem:parameter".toList
  have safe := h.append "</atem:parameter".toList (by decide)
  have he : pre ++ ['>'] = xs ++ paramEnd := by unfold pre; rw [List.append_assoc]; rfl
  obtain ⟨parts, e, a⟩ := value_prefix [] pre (by simpa [pre] using safe)
  have empty : released valuePrefix [] = "" := rfl
  simp only [List.nil_append, empty, String.empty_append] at e a
  refine ⟨parts ++ chunks (newly valuePrefix pre '>'), ?_, ?_⟩
  · rw [← he, List.map_append, Rule.trace_append]
    simp only [e, List.map_cons, List.map_nil, Rule.trace, read, character, he, cut_close,
      ↓reduceIte, List.append_nil, List.map_append, chunks_map, List.append_assoc]
  · rw [String.join_append, chunks_join, a, ← released_push _ value_closed, he,
      released, cut_close]

end Glimmer.Spec
