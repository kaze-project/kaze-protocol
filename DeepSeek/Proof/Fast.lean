import DeepSeek.Parser

namespace DeepSeek.Parser
open Kaze
open Glimmer (Utf8)
variable {A : Type}

private theorem content_char (c : Char) (a : c ≠ '<') (b : c ≠ '\n') :
    Reader.consume .content [] (.char c) =
      (.span .content [], [.text .content (String.singleton c)]) := by
  simp [Reader.consume, Reader.advance, a, b, bne_iff_ne, Atom.text, Span.send, String.isEmpty_iff]
  rfl

private theorem value_char (c : Char) (a : c ≠ '<') :
    Reader.consume .value [] (.char c) =
      (.span .value [], [.data (String.singleton c)]) := by
  simp [Reader.consume, Reader.advance, a, bne_iff_ne, Atom.text, Span.send, String.isEmpty_iff]
  rfl

theorem nextChar_eq (ts : Tools) (k : Sink A Event) (r : Reader) (w : Writer) (a : A) (c : Char) :
    nextChar ts k r w a c = dispatch ts k r w a c := by
  cases r with
  | thinking => rfl
  | span sp xs =>
    cases xs with
    | cons => cases sp <;> rfl
    | nil =>
      cases sp with
      | content =>
        rw [nextChar]
        split
        · rfl
        · next h =>
          simp at h
          simp only [dispatch, Rule.push, Reader.step, content_char _ h.1 h.2]
          rfl
      | value =>
        unfold nextChar
        split
        · rfl
        · next h =>
          simp at h
          simp only [dispatch, Rule.push, Reader.step, value_char _ h]
          cases w with
          | between => rfl
          | call i root ks ok f =>
            cases f with
            | active key hint v =>
              cases v <;> simp [Rule.push, Writer.step, Value.append, Glimmer.JsonText.Cursor.run,
                String.foldl_eq_foldl_toList]
            | _ => rfl
  | tag e t =>
    cases t with
    | body b s =>
      rw [nextChar]
      split
      · rfl
      · next h =>
        simp at h
        simp [dispatch, Rule.push, Reader.step, Reader.accept, Grammar.tag, h]
    | _ => rfl
  | _ => rfl

/-- No restriction on the consumer, the byte stream or the initial state. -/
theorem fastPipeline_eq (ts : Tools) (k : Sink A Event) :
    fastPipeline ts k = pipeline ts k := by
  funext p x
  obtain ⟨u,r,w,a⟩ := p
  cases x with
  | byte b =>
    cases u with
    | ready =>
      rw [fastPipeline]
      split
      · next hb =>
        rw [nextChar_eq]
        simp only [pipeline, Rule.push, decode, Utf8.ingest, hb, ↓reduceIte]
        rfl
      · rfl
    | _ => rfl
  | _ => cases u <;> rfl

end DeepSeek.Parser
