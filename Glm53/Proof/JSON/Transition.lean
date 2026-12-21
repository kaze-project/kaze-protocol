import Glm53.Proof.JSON.Embed

namespace Glm53.JSON
open Glimmer.JsonText Glimmer.Json.Internal
variable {ps : Pairs} {k : String} {p : Phase} {b : Builder} {n : Nat}

def structural (ps : Pairs) (k : String) (p : Phase) (b : Builder) (x : Char) (q : Cursor) :=
  Changes ps k p b q.stack.length q.phase (fun z => z.step .want q.phase x)

private theorem wsCases {x : Char} (h : Kaze.jsonWhitespace x) :
    x = ' ' ∨ x = '\n' ∨ x = '\r' ∨ x = '\t' := by
  simp [Kaze.jsonWhitespace] at h
  grind

private theorem ordinary_char (p : Phase) (x : Char) (h : Kaze.jsonWhitespace x)
    (phase : p = .want ∨ p = .after ∨ p = .firstKey ∨ p = .key ∨ p = .firstElem ∨ p = .colon)
    (ok : Good n p b) :
    Changes ps k p b n p (fun z => z.step .want p x) := by
  rcases wsCases h with rfl|rfl|rfl|rfl <;>
    rcases phase with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Changes.same ok

private theorem after (s : Cursor) (x : Char)
    (ok : Good s.stack.length p b) (free : textFree p)
    (space : Kaze.jsonWhitespace x → p = .after) (live : (s.afterValue x).phase ≠ .error) :
    structural ps k p b x (s.afterValue x) := by
  obtain ⟨q,stack,root⟩ := s
  unfold Cursor.afterValue at live ⊢
  dsimp only at live ok ⊢
  split
  · next h =>
    have e := space h
    subst p
    exact ordinary_char .after x h (by simp) ok
  · next h =>
    rw [ite_eq_right h] at live
    split
    · exact Changes.close ok free
    · exact Changes.close ok free
    · exact Changes.deeper ok free .want
    · exact Changes.deeper ok free .key
    · split at live <;> simp_all [Cursor.fail]

private theorem digit_step (x : Char) (hx : x.isDigit = true) (a : Builder) :
    a.step .want (.num .whole) x = a.push x := by
  simp only [Builder.step]
  split <;> first | rfl | contradiction

private theorem opening (s : Cursor) (x : Char)
    (ok : Good s.stack.length p b) (phase : p = .want ∨ p = .firstElem)
    (live : (s.openValue x).phase ≠ .error) :
    structural ps k p b x (s.openValue x) := by
  have free : textFree p := by rcases phase with rfl|rfl <;> trivial
  have eb : embed ps k p b = insertFrame ps k b := by rcases phase with rfl|rfl <;> rfl
  have d := ok.depth
  have empty := ok.text free
  unfold Cursor.openValue at *
  split
  · exact ⟨⟨congrArg Nat.succ d,fun _ => Nat.succ_ne_zero _,fun _ => empty⟩,
      by simp only [eb]; rfl⟩
  · exact ⟨⟨congrArg Nat.succ d,fun _ => Nat.succ_ne_zero _,fun _ => empty⟩,
      by simp only [eb]; rfl⟩
  · exact ⟨⟨d,fun h => False.elim h,fun h => False.elim h⟩,eb⟩
  · exact ⟨⟨d,fun h => False.elim h,fun _ => empty⟩,by simp only [eb]; rfl⟩
  · exact ⟨⟨d,fun h => False.elim h,fun _ => empty⟩,by simp only [eb]; rfl⟩
  · exact ⟨⟨d,fun h => False.elim h,fun _ => empty⟩,by simp only [eb]; rfl⟩
  · exact ⟨⟨d,fun h => False.elim h,fun h => False.elim h⟩,by simp only [eb]; rfl⟩
  · exact ⟨⟨d,fun h => False.elim h,fun h => False.elim h⟩,by simp only [eb]; rfl⟩
  · split
    · next hx =>
      simp only [structural,Cursor.mark,digit_step x hx]
      exact ⟨⟨d,fun h => False.elim h,fun h => False.elim h⟩,by simp only [eb]; rfl⟩
    · simp_all [Cursor.fail]


def moves (ps : Pairs) (k : String) (p : Phase) (b : Builder) (x : Char) (q : Cursor) :=
  Changes ps k p b q.stack.length q.phase (fun z => z.step p q.phase x)

private theorem number_end (s : Cursor) (x : Char) (u : Numeral)
    (ok : Good s.stack.length (.num u) b) (live : (s.afterValue x).phase ≠ .error) :
    moves ps k (.num u) b x (s.afterValue x) := by
  have a := Changes.number (ps := ps) (k := k) u ok
  obtain ⟨q,stack,root⟩ := s
  unfold Cursor.afterValue at live ⊢
  dsimp only at live a ⊢
  split
  · next h => rcases wsCases h with rfl|rfl|rfl|rfl <;> exact a
  · next h =>
    rw [ite_eq_right h] at live
    split
    · exact a.thenDo (Changes.close a.1 trivial)
    · exact a.thenDo (Changes.close a.1 trivial)
    · exact a.thenDo (Changes.deeper a.1 trivial .want)
    · exact a.thenDo (Changes.deeper a.1 trivial .key)
    · split at live <;> simp_all [Cursor.fail]

private theorem number_more (ok : Good n (.num u) b) (v : Numeral) (x : Char) :
    Changes ps k (.num u) b n (.num v) (fun z => z.step (.num u) (.num v) x) :=
  ⟨⟨ok.depth,fun e => False.elim e,fun e => False.elim e⟩,rfl⟩

private theorem numeric (s : Cursor) (x : Char) (u : Numeral)
    (ok : Good s.stack.length (.num u) b) (phase : s.phase = .num u)
    (live : (s.inNumber u x).phase ≠ .error) :
    moves ps k (.num u) b x (s.inNumber u x) := by
  obtain ⟨q,stack,root⟩ := s
  have h : q = .num u := phase
  subst q
  unfold Cursor.inNumber at *
  repeat' split
  all_goals first | exact number_more ok _ _ | (apply number_end _ x _ ok; simp_all) |
    simp_all [Cursor.fail]

private theorem nextChar (key : Bool) (a e : Escape) (ok : Good n (.str key a) b)
    (f : Builder → Builder) (d : (f b).stack = b.stack)
    (eq : f (insertFrame ps k b) = insertFrame ps k (f b)) :
    Changes ps k (.str key a) b n (.str key e) f := by
  refine ⟨⟨by rw [d,ok.depth],?_,fun h => False.elim h⟩,eq⟩
  cases key <;> exact ok.position

private theorem more_string (key : Bool) (a e : Escape) (x : Char)
    (ok : Good n (.str key a) b) (unfinished : a = .normal → x ≠ '"') :
    Changes ps k (.str key a) b n (.str key e) (fun z => z.char key a x) := by
  apply nextChar key a e ok
  · unfold Builder.char
    repeat' (first | split | dsimp only)
    all_goals first | rfl | contradiction | simp_all
  · unfold Builder.char
    repeat' (first | split | dsimp only)
    all_goals first | rfl | contradiction | simp_all

private theorem in_string (key : Bool) (esc : Escape) (x : Char)
    (ok : Good n (.str key esc) b) (live : inString key esc x ≠ .error) :
    Changes ps k (.str key esc) b n (inString key esc x) (fun z => z.char key esc x) := by
  by_cases finish : esc = .normal ∧ x = '"'
  · obtain ⟨rfl,rfl⟩ := finish
    cases key
    · exact Changes.string ok
    · exact Changes.endKey ok
  · have ne : esc = .normal → x ≠ '"' := fun e u => finish ⟨e,u⟩
    have state : ∃ a, inString key esc x = .str key a := by
      simp only [inString] at live ⊢
      repeat' (first | split | dsimp only)
      all_goals first | exact ⟨_,rfl⟩ | simp_all
    obtain ⟨a,ha⟩ := state
    rw [ha]
    exact more_string _ _ _ _ ok ne


private theorem internal_step (ok : Good n p b) (h : inner p) (free : textFree p) (q : Phase) :
    Changes ps k p b n q id := by
  cases n with
  | zero => exact False.elim (ok.position h rfl)
  | succ n => exact Changes.deeper ok free q

theorem move_step (s : Cursor) (x : Char) (ok : Good s.stack.length s.phase b)
    (live : (s.step x).phase ≠ .error) :
    moves ps k s.phase b x (s.step x) := by
  obtain ⟨p,stack,root⟩ := s
  dsimp only at *
  cases p with
  | error => exact False.elim (live rfl)
  | num u => exact numeric _ _ _ ok rfl live
  | str key e => exact in_string key e x ok live
  | keyword xs =>
    cases xs with
    | nil => exact False.elim (live rfl)
    | cons y ys =>
      by_cases h : x = y
      · subst x
        cases ys with
        | nil =>
          simp only [Cursor.step,↓reduceIte]
          exact Changes.keyword _ ok
        | cons =>
          simp only [Cursor.step,↓reduceIte]
          exact ⟨⟨ok.depth,fun e => False.elim e,ok.text⟩,rfl⟩
      · simp [Cursor.step,h,Cursor.fail] at live
  | after => exact after _ x ok trivial (fun _ => rfl) live
  | want =>
    simp only [Cursor.step] at live ⊢
    split
    · next h => exact ordinary_char .want x h (by simp) ok
    · apply opening _ x ok (Or.inl rfl); simp_all
  | firstElem =>
    simp only [Cursor.step] at live ⊢
    split
    · next h => exact ordinary_char .firstElem x h (by simp) ok
    · next h =>
      split
      · apply after (p := .firstElem) ⟨.firstElem,stack,root⟩ x ok trivial (fun hh => (h hh).elim); simp_all
      · apply opening _ x ok (Or.inr rfl); simp_all
  | firstKey =>
    simp only [Cursor.step] at live ⊢
    split
    · next h => exact ordinary_char .firstKey x h (by simp) ok
    · next h =>
      split
      · apply after (p := .firstKey) ⟨.firstKey,stack,root⟩ x ok trivial (fun hh => (h hh).elim); simp_all
      · split
        · next hx => subst x; exact internal_step ok trivial trivial (.str true .normal)
        · simp_all [Cursor.fail]
  | key =>
    simp only [Cursor.step] at live ⊢
    split
    · next h => exact ordinary_char .key x h (by simp) ok
    · split
      · next hx => subst x; exact internal_step ok trivial trivial (.str true .normal)
      · simp_all [Cursor.fail]
  | colon =>
    simp only [Cursor.step] at live ⊢
    split
    · next h => exact ordinary_char .colon x h (by simp) ok
    · split
      · next hx => subst x; exact internal_step ok trivial trivial .want
      · simp_all [Cursor.fail]

def envelop (ps : Pairs) (k : String) (a : Tape) : Tape :=
  (a.1.wrap, embed ps k a.1.phase a.2)

theorem envelop_fold (ps : Pairs) (k : String) (a : Tape) (xs : List Char)
    (ok : Good a.1.stack.length a.1.phase a.2)
    (live : (xs.foldl Cursor.step a.1).phase ≠ .error) :
    let endState := xs.foldl step a
    Good endState.1.stack.length endState.1.phase endState.2 ∧
      xs.foldl step (envelop ps k a) = envelop ps k endState := by
  induction xs generalizing a with
  | nil => exact ⟨ok,rfl⟩
  | cons x xs ih =>
    have head : (a.1.step x).phase ≠ .error := fun e => live (Cursor.error_absorbs xs _ e)
    have change := move_step (ps := ps) (k := k) a.1 x ok head
    have first : step (envelop ps k a) x = envelop ps k (step a x) := by
      simp only [step,envelop,step_wrap _ _ head]
      exact Prod.ext rfl change.2
    simp only [List.foldl_cons,first]
    exact ih _ change.1 live

end Glm53.JSON
