import DeepSeek.Proof.Boundary
import DeepSeek.Proof.Document

namespace DeepSeek.Spec
open Kaze

abbrev State := Scan × Document

/-- Execute the finite-word grammar on a continuation and retain its
residual document. This operation is used only in the proofs. -/
def play (ts : Tools) (s : State) (xs : List Glyph) : State :=
  let r := Rule.trace read s.1 xs
  (r.1, (Rule.trace (emit ts) s.2 r.2).1)

@[simp] theorem play_nil (ts : Tools) (s : State) : play ts s [] = s := rfl

theorem play_append (ts : Tools) (s : State) (xs ys : List Glyph) :
    play ts s (xs ++ ys) = play ts (play ts s xs) ys := by
  simp only [play, Rule.trace_append]

def runWord (ts : Tools) (s : State) (w : Word) := play ts s (w.map Glyph.atom)

@[simp] theorem runWord_nil (ts : Tools) (s : State) : runWord ts s [] = s := rfl

theorem runWord_append (ts : Tools) (s : State) (xs ys : Word) :
    runWord ts s (xs ++ ys) = runWord ts (runWord ts s xs) ys := by
  simp only [runWord, List.map_append, play_append]

/-- Direct concatenation in the document, with no event serialization. -/
def put (k : Span) (d : Document) (s : String) : Document :=
  match k, d.current with
  | .content, _ => { d with content := d.content ++ s }
  | .value, .value inv p => { d with current := .value inv {p with raw := p.raw ++ s} }
  | .value, _ => d

@[simp] theorem put_empty (k : Span) (d : Document) : put k d "" = d := by
  cases d with
  | mk r t xs c n => cases k <;> cases c <;> simp [put]

theorem put_append (k : Span) (d : Document) (s t : String) :
    put k (put k d s) t = put k d (s ++ t) := by
  obtain ⟨r,t',xs,c,n⟩ := d
  cases k <;> cases c <;> simp [put, String.append_assoc]

theorem put_send (ts : Tools) (k : Span) (d : Document) (s : String) :
    (Rule.trace (emit ts) d (k.send s)).1 = put k d s := by
  by_cases h : s.isEmpty = true
  · rw [String.isEmpty_iff.mp h, put_empty]; cases k <;> rfl
  obtain ⟨r,t,xs,c,n⟩ := d
  cases k <;> cases c <;> simp only [Span.send, ite_eq_right h] <;> rfl

def released (k : Span) (xs : Word) : String := spell (cut k xs).1

theorem released_push (k : Span) (xs : Word) (a : Atom) :
    released k xs ++ spell ((cut k (xs ++ [a])).1.drop (cut k xs).1.length) =
      released k (xs ++ [a]) := by
  simp only [released, cut_append k xs [a], List.drop_left, spell_append]

theorem can_extend {k : Span} {xs : Word} {a : Atom} (h : k.literal (xs ++ [a])) :
    read (.history k xs) (.atom a) = extend k xs a := by
  cases k with
  | value => cases a with
    | char => rfl
    | marker m => cases m <;> rfl
  | content =>
    cases a with
    | char => rfl
    | marker m =>
      cases m with
      | dsml => rfl
      | think => exact False.elim (h.2.1 (by simp))
      | endThink => exact False.elim (h.2.2 (by simp))

private theorem add_literal (ts : Tools) (d : Document) (k : Span) (xs : Word) (a : Atom)
    (h : k.literal (xs ++ [a])) :
    runWord ts (.history k xs, put k d (released k xs)) [a] =
      (.history k (xs ++ [a]), put k d (released k (xs ++ [a]))) := by
  simp only [runWord, play, List.map_cons, List.map_nil, Rule.trace, can_extend h, extend,
    not_matched h, Bool.false_eq_true, ↓reduceIte, List.append_nil, put_send, put_append,
    released_push]

private theorem literals (ts : Tools) (d : Document) (k : Span) (xs ys : Word)
    (h : k.literal (xs ++ ys)) :
    runWord ts (.history k xs, put k d (released k xs)) ys =
      (.history k (xs ++ ys), put k d (released k (xs ++ ys))) := by
  induction ys generalizing xs with
  | nil => simp
  | cons a ys ih =>
    rw [← List.singleton_append, ← List.append_assoc] at h
    rw [← List.singleton_append, runWord_append, add_literal _ _ _ _ _ (literal_left h), ih _ h]
    simp

theorem literal_span (ts : Tools) (d : Document) (k : Span) (xs : Word)
    (h : k.literal xs) :
    runWord ts (.history k [], d) xs = (.history k xs, put k d (released k xs)) := by
  simpa [released, cut] using literals ts d k [] xs (by simpa)

private theorem last (ts : Tools) (d : Document) (k : Span) (xs : Word) :
    runWord ts (.history k (xs ++ beforeEnd k), put k d (released k (xs ++ beforeEnd k)))
      [.char '>'] =
    (.tag k.boundary.1 .gap,
      (Rule.trace (emit ts) (put k d (spell xs)) k.boundary.2).1) := by
  have e : xs ++ beforeEnd k ++ [.char '>'] = xs ++ k.delimiter := by
    rw [List.append_assoc, append_beforeEnd]
  have next : read (.history k (xs ++ beforeEnd k)) (.atom (.char '>')) =
      extend k (xs ++ beforeEnd k) (.char '>') := by cases k <;> rfl
  have hit : k.matched k.delimiter = true := by cases k <;> decide
  have total := released_push k (xs ++ beforeEnd k) (.char '>')
  rw [e, cut_end] at total
  have done : released k (xs ++ k.delimiter) = spell xs := by rw [released, cut_end]
  simp only [runWord, play, List.map_cons, List.map_nil, Rule.trace, next, extend,
    e, cut_end, hit, ↓reduceIte, List.append_nil, Rule.trace_append, put_send,
    put_append, total, done]

/-- A delimiter-free span and its complete closing boundary. Covers
overlapping partial marker runs and arbitrary trailing line feeds. -/
theorem delimited (ts : Tools) (d : Document) (k : Span) (xs : Word)
    (h : k.literal xs) :
    runWord ts (.history k [], d) (xs ++ k.delimiter) =
    (.tag k.boundary.1 .gap,
      (Rule.trace (emit ts) (put k d (spell xs)) k.boundary.2).1) := by
  rw [← append_beforeEnd, ← List.append_assoc, runWord_append, literal_span _ _ _ _ (literal_before h)]
  exact last ..

theorem close_content (ts : Tools) (d : Document) (s : String) (r : End) :
    play ts (.history .content [], d) ((letters s).map Glyph.atom ++ [.finish r 0]) =
      (.done {zone := .content, reason := some r}, {d with content := d.content ++ s}) := by
  rw [play_append]
  change play ts (runWord ts _ _) _ = _
  rw [literal_span _ _ _ _ (plain_literal s)]
  have hf : (cut .content (letters s)).2 <:+ letters s := ⟨_, cut_join ..⟩
  have no : (cut .content (letters s)).2.contains (.marker .dsml) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hm := hf.subset (List.contains_iff_mem.mp h)
    simp [letters] at hm
  have total : released .content (letters s) ++ spell (cut .content (letters s)).2 = s := by
    rw [released, ← spell_append, cut_join, spell_letters]
  simp only [play, Rule.trace, read, Scan.position, Span.zone, Scan.held, Grammar.stop, no,
    Bool.false_eq_true, ↓reduceIte, Prod.map, id_eq, List.append_nil, put_send, String.append_assoc,
    total, put]
  rfl

end DeepSeek.Spec
