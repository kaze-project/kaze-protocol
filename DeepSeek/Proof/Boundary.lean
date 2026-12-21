import DeepSeek.Proof.Reader

/-! Why the exact framing does not consume user newlines or payload text,
and a bound on the part that can still change its interpretation. -/
namespace DeepSeek

def Span.delimiter : Span → Word
  | .content => framedStart
  | .value => parameterEnd

def Span.literal (k : Span) (w : Word) : Prop :=
  match k with
  | .content => ¬ callsStart <:+: w ∧ .marker .think ∉ w ∧ .marker .endThink ∉ w
  | .value => ¬ parameterEnd <:+: w

namespace Spec

theorem length_bound (k : Span) (w : Word) (h : k.candidate w = true) :
    w.length ≤ k.delimiter.length := by
  cases k <;> simp only [Span.candidate, Bool.or_eq_true, List.isPrefixOf_iff_prefix] at h
  · rcases h with h|h
    · exact h.length_le
    · exact Nat.le_trans h.length_le (by decide)
  · exact h.length_le

theorem delay_bound (k : Span) (w : Word) (p : k.candidate w = true)
    (h : k.matched w = false) : w.length < k.delimiter.length := by
  have le := length_bound k w p
  apply Nat.lt_of_le_of_ne le
  intro eq
  cases k <;> simp only [Span.candidate, Bool.or_eq_true, List.isPrefixOf_iff_prefix] at p
  · rcases p with p|p
    · rw [p.eq_of_length eq] at h; contradiction
    · have lt : callsStart.length < Span.content.delimiter.length := by decide
      exact (Nat.not_lt.mpr p.length_le) (eq ▸ lt)
  · rw [p.eq_of_length eq] at h; contradiction

theorem cut_end (k : Span) (xs : Word) :
    cut k (xs ++ k.delimiter) = (xs, k.delimiter) := by
  have h := longest k (List.suffix_append xs k.delimiter) (by cases k <;> decide)
  have le := length_bound k _ (possible k (xs ++ k.delimiter))
  have e := h.eq_of_length (Nat.le_antisymm h.length_le le)
  have all := cut_join k (xs ++ k.delimiter)
  rw [← e] at all
  exact Prod.ext (List.append_cancel_right all) e.symm

private theorem infix_before {as xs : Word} {c : Atom}
    (h : (as ++ [.char '>']) <:+: xs ++ [c]) (hc : c ≠ .char '>') :
    as ++ [.char '>'] <:+: xs := by
  obtain ⟨pre, post, eq⟩ := h
  by_cases e : post = []
  · subst post
    simp only [List.append_nil, ← List.append_assoc] at eq
    obtain ⟨_,eq⟩ := List.append_inj' eq (by simp)
    simp at eq
    exact False.elim (hc eq.symm)
  · have h' := congrArg List.dropLast eq
    rw [List.dropLast_append_of_ne_nil e, List.dropLast_concat] at h'
    exact ⟨pre, post.dropLast, h'⟩

private theorem no_gt {as xs : Word} (h : ¬ (as ++ [.char '>']) <:+: xs)
    (ys : Word) (hy : .char '>' ∉ ys) : ¬ (as ++ [.char '>']) <:+: xs ++ ys := by
  induction ys generalizing xs with
  | nil => simpa
  | cons y ys ih =>
    simp at hy
    simpa using ih (xs := xs ++ [y]) (fun e => h (infix_before e (Ne.symm hy.1))) hy.2

/-- All but the final atom of a canonical delimiter. -/
def beforeEnd : Span → Word
  | .content => letters "\n\n<" ++ [.marker .dsml] ++ letters " calls"
  | .value => letters "</" ++ [.marker .dsml] ++ letters " parameter"

theorem append_beforeEnd (k : Span) : beforeEnd k ++ [.char '>'] = k.delimiter := by
  cases k <;> rfl

theorem literal_before {k : Span} {xs : Word} (h : k.literal xs) :
    k.literal (xs ++ beforeEnd k) := by
  cases k with
  | content =>
    refine ⟨no_gt (as := .char '<' :: .marker .dsml :: letters " calls") h.1 _ (by decide), ?_, ?_⟩
    · exact fun e => (List.mem_append.mp e).elim h.2.1 (by decide)
    · exact fun e => (List.mem_append.mp e).elim h.2.2 (by decide)
  | value => exact no_gt (as := beforeEnd .value) h _ (by decide)

theorem literal_left {k : Span} {xs ys : Word} (h : k.literal (xs ++ ys)) :
    k.literal xs := by
  cases k with
  | value => exact fun e => h (List.infix_append_of_infix_left e)
  | content =>
    exact ⟨fun e => h.1 (List.infix_append_of_infix_left e),
      fun e => h.2.1 (List.mem_append_left _ e), fun e => h.2.2 (List.mem_append_left _ e)⟩

theorem not_matched {k : Span} {xs : Word} (h : k.literal xs) :
    k.matched (cut k xs).2 = false := by
  have hf : (cut k xs).2 <:+: xs := List.IsSuffix.isInfix ⟨_, cut_join k xs⟩
  apply Bool.eq_false_iff.mpr
  intro found
  cases k <;> simp only [Span.matched, Bool.or_eq_true, beq_iff_eq] at found
  · rcases found with e|e <;> rw [e] at hf
    · exact h.1 ((show callsStart <:+: framedStart from
        (List.suffix_append [Atom.char '\n', .char '\n'] callsStart).isInfix).trans hf)
    · exact h.1 hf
  · rw [found] at hf; exact h hf

theorem plain_literal (s : String) : Span.content.literal (letters s) := by
  have absent (m : Mark) : Atom.marker m ∉ letters s := by simp [letters]
  exact ⟨fun e => absent .dsml (e.subset (by simp [callsStart])), absent _, absent _⟩

end Spec
end DeepSeek
