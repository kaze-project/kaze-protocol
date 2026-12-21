import DeepSeek.Proof.Fast
import DeepSeek.Proof.Sinks
import Glimmer.Proof.Quoted

namespace DeepSeek.Parser
open Kaze
variable {A : Type}

private theorem run_scalar (ts : Tools) (k : Sink A Event) (r : Reader) (w : Writer) (a : A)
    (hr : isRun .ready r = true) (u : Glimmer.Utf8) (b : UInt8) (c : Char)
    (hb : u.ingest b = (.ready,[.char c])) (ok : literalIn r c = true) :
    fastPipeline ts k (u,r,w,a) (.byte b) = pushRun k r w a (String.singleton c) := by
  have eq : fastPipeline ts k (u,r,w,a) (.byte b) =
      (.ready, nextChar ts k r w a c) := by
    rw [fastPipeline_eq, nextChar_eq]
    simp only [pipeline, Kaze.Rule.push, decode, hb]
    rfl
  rw [eq]
  cases r with
  | thinking => rfl
  | span sp xs =>
    cases xs with
    | cons => contradiction
    | nil =>
      cases sp with
      | content =>
        simp [literalIn] at ok
        simp [nextChar, pushRun, ok]
      | value =>
        simp [literalIn] at ok
        cases w with
        | between => simp [nextChar, pushRun, ok]
        | call i root ks good field =>
          cases field with
          | active key h v =>
            cases v <;> simp [nextChar, pushRun, ok, Value.append,
              Glimmer.JsonText.Cursor.run, String.foldl_eq_foldl_toList]
          | _ => simp [nextChar, pushRun, ok]
  | _ => contradiction

private theorem run_extend (k : Sink A Event) (hk : Compatible k)
    (r : Reader) (w : Writer) (a : A) (hr : isRun .ready r = true) (s t : String) :
    let y := pushRun k r w a s
    pushRun k r y.2.2.1 y.2.2.2 t = pushRun k r w a (s ++ t) := by
  have data : ∀ i e, k (k a (.data i e s)) (.data i e t) = k a (.data i e (s ++ t)) :=
    fun i e => hk a (.data i e) s t
  have text : ∀ ch, k (k a (.text ch s)) (.text ch t) = k a (.text ch (s ++ t)) :=
    fun ch => hk a (.text ch) s t
  have app (v : Value) :
      (v.append s).append t = v.append (s ++ t) ∧ (v.append s).encoding = v.encoding := by
    cases v <;> simp [Value.append, String.append_assoc, Glimmer.JsonText.Cursor.run_append,
      Value.encoding]
  cases r with
  | thinking => simp [pushRun, text]
  | span sp xs =>
    cases sp with
    | content => simp [pushRun, text]
    | value =>
      cases w with
      | between => rfl
      | call i root ks ok field =>
        cases field with
        | active key h v => simp [pushRun, (app v).1, (app v).2, data]
        | _ => rfl
  | _ => contradiction

/-- Interpret a possibly empty, possibly split prefix of the current piece.
Empty runs must not even deliver an empty payload to the consumer. -/
private def partialRun (k : Sink A Event) (r : Reader) (w : Writer) (a : A)
    (s : String) (u : Glimmer.Utf8) : Pipeline A :=
  (u,r,if s = "" then (w,a) else (pushRun k r w a s).2.2)

private theorem silent (ts : Tools) (k : Sink A Event) (r : Reader) (w : Writer) (a : A)
    (s : String) (u next : Glimmer.Utf8) (b : UInt8) (hb : u.ingest b = (next,[])) :
    fastPipeline ts k (partialRun k r w a s u) (.byte b) = partialRun k r w a s next := by
  rw [fastPipeline_eq]
  simp only [pipeline, partialRun, Kaze.Rule.push, decode, hb]
  rfl

private theorem pending (u next : Glimmer.Utf8) (b : UInt8) (hb : u.ingest b = (next,[])) :
    next ≠ .ready := by
  rintro rfl
  cases u <;> simp only [Glimmer.Utf8.ingest] at hb <;> repeat' split at hb
  all_goals simp [Glimmer.Utf8.scalar, Glimmer.Utf8.reject] at hb

private theorem run_one (ts : Tools) (k : Sink A Event) (hk : Compatible k)
    (r : Reader) (w : Writer) (a : A) (hr : isRun .ready r = true)
    (s : String) (u : Glimmer.Utf8) (b : UInt8) (c : Char) (hb : u.ingest b = (.ready,[.char c]))
    (ok : literalIn r c = true) :
    fastPipeline ts k (partialRun k r w a s u) (.byte b) =
      partialRun k r w a (s.push c) .ready := by
  have ne : s.push c ≠ "" := by simp
  rw [partialRun, partialRun, ite_eq_right ne]
  by_cases hs : s = ""
  · subst s
    rw [ite_eq_left rfl, run_scalar _ _ _ _ _ hr _ _ _ hb ok]
    rfl
  · rw [ite_eq_right hs, run_scalar _ _ _ _ _ hr _ _ _ hb ok, run_extend _ hk _ _ _ hr,
        String.append_singleton]
    rfl

private theorem plain_extend (v : Vocab) (ts : Tools) (k : Sink A Event) (hk : Compatible k)
    (r : Reader) (w : Writer) (a : A) (hr : isRun .ready r = true)
    (s text : String) (u : Glimmer.Utf8) (i n : Nat) (h : plain v r s u i n = some text)
    (nonempty : n ≠ 0 ∨ u ≠ .ready ∨ s ≠ "") :
    v.readRange (fastPipeline ts k) (partialRun k r w a s u) i n = pushRun k r w a text := by
  induction n generalizing s u i with
  | zero =>
    cases u <;> simp [plain] at h
    subst text
    simp only [ne_eq, not_true_eq_false, false_or] at nonempty
    rw [Vocab.readRange, partialRun, ite_eq_right nonempty]
    rfl
  | succ n ih =>
    simp only [plain] at h
    rw [Vocab.readRange]
    split at h
    · next next hb =>
      rw [silent _ _ _ _ _ _ _ _ _ hb]
      exact ih _ _ _ h (.inr (.inl (pending _ _ _ hb)))
    · next c hb =>
      split at h
      · next ok =>
        rw [run_one _ _ hk _ _ _ hr _ _ _ _ hb ok]
        exact ih _ _ _ h (.inr (.inr (by simp)))
      · contradiction
    · contradiction

private theorem plain_eq (v : Vocab) (ts : Tools) (k : Sink A Event) (hk : Compatible k)
    (r : Reader) (w : Writer) (a : A) (hr : isRun .ready r = true)
    (text : String) (i n : Nat) (pos : 0 < n) (h : plain v r "" .ready i n = some text) :
    v.readRange (fastPipeline ts k) (.ready,r,w,a) i n = pushRun k r w a text :=
  plain_extend v ts k hk r w a hr "" text .ready i n h (.inl (Nat.ne_of_gt pos))

theorem runId_eq (v : Vocab) (ts : Tools) (k : Sink A Event) (hk : Compatible k) :
    runId v ts k = v.feedId (fastPipeline ts k) := by
  funext p id
  obtain ⟨u,r,w,a⟩ := p
  simp only [runId, Vocab.feedId]
  split
  · split
    · next ok =>
      split
      · next s hs =>
        split at hs
        · next hr =>
          cases u <;> try contradiction
          exact (plain_eq v ts k hk r w a hr s _ _ (by omega) hs).symm
        · contradiction
      · rfl
    · rfl
  · rfl

/-- Both coalescing consumers in the production parser satisfy the
hypothesis. A caller with an arbitrary accumulator can always use feedWith. -/
theorem feedRuns_eq (p : Parser) (k : Sink A Event) (hk : Compatible k) (a : A) (ids : Array TokenId) :
    p.feedRuns k a ids = p.feedWith k a ids := by
  rw [feedRuns, runId_eq _ _ _ hk, feedWith]

end DeepSeek.Parser
