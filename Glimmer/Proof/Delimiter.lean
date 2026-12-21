import Glimmer.Delimiter

namespace Glimmer.Spec

theorem cut_join (p : Word → Bool) (xs : Word) :
    (cut p xs).1 ++ (cut p xs).2 = xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih => rw [cut]; split <;> simp [ih]

theorem cut_positive (p : Word → Bool) (h : p [] = true) (xs : Word) :
    p (cut p xs).2 = true := by
  induction xs with
  | nil => exact h
  | cons c cs ih => rw [cut]; split <;> assumption

theorem cut_longest (p : Word → Bool) (xs ys : Word)
    (hs : ys <:+ xs) (hp : p ys = true) : ys <:+ (cut p xs).2 := by
  induction xs with
  | nil => exact hs
  | cons c cs ih =>
    rw [cut]
    split
    · exact hs
    · apply ih
      obtain ⟨pre, e⟩ := hs
      cases pre with
      | nil => simp only [List.nil_append] at e; subst ys; contradiction
      | cons b bs =>
        simp only [List.cons_append, List.cons.injEq] at e
        exact ⟨bs, e.2⟩

def LeftClosed (p : Word → Bool) : Prop := ∀ x y, p (x ++ y) = true → p x = true

/-- It suffices to retain the ambiguous suffix, even for arbitrary future
input. The rejected prefix cannot become part of a delimiter again. -/
theorem cut_append (p : Word → Bool) (h : LeftClosed p) (xs ys : Word) :
    cut p (xs ++ ys) =
      let a := cut p xs
      let b := cut p (a.2 ++ ys)
      (a.1 ++ b.1, b.2) := by
  induction xs with
  | nil => simp [cut]
  | cons c cs ih =>
    by_cases e : p (c :: cs) = true
    · rw [cut.eq_2 p c cs, ite_eq_left e]; simp
    · have ne : ¬ p (c :: (cs ++ ys)) = true := fun t => e (h _ _ t)
      rw [List.cons_append, cut, ite_eq_right ne, cut.eq_2 p c cs, ite_eq_right e, ih]
      rfl

theorem value_closed : LeftClosed valuePrefix := by
  intro x y e
  simp only [valuePrefix, Bool.or_eq_true, List.isPrefixOf_iff_prefix] at *
  have h := List.prefix_append x y
  rcases e with (e | e) | e
  · exact .inl (.inl (h.trans e))
  · exact .inl (.inr (h.trans e))
  · exact .inr (h.trans e)

theorem routing_closed : LeftClosed routingPrefix := by
  intro x y h
  match x with
  | [] => rfl
  | [a] =>
    by_cases e : a = 't'
    · subst a; rfl
    · simp [routingPrefix, e] at h
  | [a,b] =>
    by_cases e : a = 't'
    · subst a
      by_cases f : b = 'o'
      · subst b; rfl
      · simp [routingPrefix, f] at h
    · simp [routingPrefix, e] at h
  | a :: b :: c :: rest =>
    by_cases e : a = 't' <;> by_cases f : b = 'o' <;> by_cases g : c = '=' <;>
      simp_all [routingPrefix]

theorem value_bound (w : Word) (h : valuePrefix w = true) : w.length ≤ 17 := by
  simp only [valuePrefix, Bool.or_eq_true, List.isPrefixOf_iff_prefix] at h
  rcases h with (h | h) | h <;> exact Nat.le_trans h.length_le (by decide)

end Glimmer.Spec

namespace Glimmer.Buffer

theorem seek_eq (p : Word → Bool) (s : String) (w : Word) :
    seek p s w = (s ++ String.ofList (Spec.cut p w).1, (Spec.cut p w).2) := by
  induction w generalizing s with
  | nil => simp [seek, Spec.cut]
  | cons x xs ih =>
    rw [seek, Spec.cut]
    split
    · simp
    · rw [ih]
      simp [String.ofList_cons, String.push_eq_append, -String.append_singleton, String.append_assoc]

theorem body_eq (w : Route) (c : Char) :
    ((body w c).1.toList, (body w c).2.val.toList) = Spec.cut routingPrefix (w.val.toList ++ [c]) := by
  unfold body
  split
  · next h =>
    have e : routingPrefix [c] = false := by simp [routingPrefix, h.2]
    simp [empty, h.1, Spec.cut, e]
  · split
    · next h =>
      have e := extend _ w.property (by rw [String.length_toList]; exact h.1) c h.2
      suffices ∀ x, routingPrefix x = true → Spec.cut routingPrefix x = ([], x) by
        simp [this _ e]
      intro x hx
      cases x with
      | nil => rfl
      | cons x xs => rw [Spec.cut, ite_eq_left hx]
    · simp [seek_eq]

private theorem value_single (c : Char) (h : c ≠ '<') (h' : c ≠ '\n') :
    valuePrefix [c] = false := by
  change ([c].isPrefixOf ('<' :: paramEnd.tail) || [c].isPrefixOf ('<' :: invokeEnd.tail) ||
    [c].isPrefixOf ('\n' :: invokeEnd)) = false
  simp [List.isPrefixOf_cons_cons, h, h']

theorem value_eq (w : Word) (c : Char) :
    ((value w c).1.toList, (value w c).2) = Spec.cut valuePrefix (w ++ [c]) := by
  unfold value
  split
  · next h =>
    simp only [Bool.and_eq_true, List.isEmpty_iff, bne_iff_ne] at h
    simp [h.1.1, Spec.cut, value_single c h.1.2 h.2]
  · simp [seek_eq]

end Glimmer.Buffer
