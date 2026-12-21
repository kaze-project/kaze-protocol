import Glimmer.Proof.ToolTurn

/-! Recover a list of messages from a rendering of the template. -/
open Kaze

namespace Glimmer.Spec

def TextOnly (xs : List Item) : Prop := ∀ x ∈ xs, ∃ c s, x = .text c s

inductive Frame : Message → List Item → Prop where
  | text {r s xs} : TextOnly xs → (∀ k : View, k.collect xs = k.select r.channel s) →
      Frame (.text r s) xs
  | tool (n : String) (ps : List Parameter) :
      Frame (.tool n (rawFields ps)) ([.tool n] ++ invocation n ps ++ [.endBlock])

inductive Frames : List Message → List Item → Prop where
  | nil : Frames [] []
  | cons {m ms xs ys} : Frame m xs → Frames ms ys → Frames (m :: ms) (xs ++ ys)

namespace Message

def startAt (first : Bool) : Scan :=
  .field (.header (if first then .initial else .between)) []

def endAt (last : Option End) (ch : Channel) : Scan :=
  match last with
  | none => startAt false
  | some r => .done {zone := .body ch, reason := some r}

def finalChannel : Message → Channel
  | .text who _ => who.channel
  | .tool .. => .trailing

def prefixWord (first : Bool) (n : String) : List Glyph :=
  let short := " to=" ++ n
  if first then textWord short else .ctrl .start :: textWord ("assistant" ++ short)

def frameWord (m : Message) (first : Bool) (last : Option End) : List Glyph :=
  prefixWord first m.name ++ [.ctrl .message] ++ textWord m.body ++ [.ctrl (boundary last)]

theorem frame_decode (m : Message) (first : Bool) (last : Option End) :
    Rule.trace utf8 [] (m.frame first last) = ([], m.frameWord first last) := by
  cases first <;>
    simp only [frame, frameWord, header, prefixWord, textWord, ordinary, Rule.trace_append,
      Rule.trace, utf8, decode_string, List.append_nil, List.nil_append, List.append_assoc,
      List.cons_append, ↓reduceIte, Bool.false_eq_true]

private theorem long_header (s : String) :
    Grammar.recipient .explicitStart ("assistant" ++ s) = Grammar.recipient .initial s := by
  simp [Grammar.recipient]

theorem read_prefix (first : Bool) (n : String)
    (ok : Grammar.recipient .initial (" to=" ++ n) = some n) :
    Rule.trace read (startAt first) (prefixWord first n ++ [.ctrl .message]) =
      (.field (Grammar.route n).1 [], (Grammar.route n).2) := by
  cases first with
  | true =>
    simp only [startAt, prefixWord, textWord, ↓reduceIte, Rule.trace_append, header_exact]
    simp only [Rule.trace, read, Scan.pending, String.ofList_toList, Grammar.control, ok,
      Grammar.go, jump, List.nil_append, List.append_nil]
  | false =>
    have e : read (startAt false) (.ctrl .start) = (.field (.header .explicitStart) [], []) := by
      have ne : (Origin.between != Origin.explicitStart) = true := rfl
      have empty : "".trimAscii.isEmpty = true := by
        let t := "".dropWhile Char.isWhitespace
        have a : t.copy = "" := (String.append_eq_empty_iff.mp
          (String.takeWhile_append_dropWhile (s := "") (pat := Char.isWhitespace))).2
        have b := String.Slice.dropEndWhile_append_takeEndWhile (s := t) (pat := Char.isWhitespace)
        exact String.Slice.copy_eq_empty_iff.mp (String.append_eq_empty_iff.mp (b.trans a)).1
      simp [read, startAt, Scan.pending, Grammar.control, jump, ne, empty]
    simp only [prefixWord, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      Rule.trace, e, List.nil_append]
    rw [Rule.trace_append, textWord, header_exact]
    simp only [Rule.trace, read, Scan.pending, String.ofList_toList, Grammar.control, long_header,
      ok, Grammar.go, jump, List.nil_append, List.append_nil]

end Message

theorem TextOnly.append {xs ys : List Item} (h : TextOnly xs) (k : TextOnly ys) :
    TextOnly (xs ++ ys) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (h x) (k x)

theorem TextOnly.say (ch : Channel) (s : String) : TextOnly (Grammar.say ch s) := by
  unfold Grammar.say
  split
  · simp [TextOnly]
  · exact fun x hx => ⟨ch, s, List.mem_singleton.mp hx⟩

private theorem text_only (ch : Channel) (xs ys : Word) :
    TextOnly (Rule.trace read (.field (.body ch) xs) (ys.map Glyph.char)).2 := by
  induction ys generalizing xs with
  | nil => simp [TextOnly]
  | cons c cs ih => exact TextOnly.append (TextOnly.say ch (newly routingPrefix xs c)) (ih (xs ++ [c]))

private theorem end_body (last : Option End) (ch : Channel) (xs : Word) :
    Rule.trace read (.field (.body ch) xs) [.ctrl (Message.boundary last)] =
    (Message.endAt last ch, Grammar.say ch (String.ofList (cut routingPrefix xs).2)) := by
  cases last <;>
    simp only [Message.boundary, Rule.trace, read, Grammar.control, Grammar.finish,
      jump, Message.endAt, Scan.pending, List.append_nil] <;> rfl

theorem read_body (r : Recipient) (s : String) (last : Option End) :
    let q := Rule.trace read (.field (.body r.channel) [])
      (textWord s ++ [.ctrl (Message.boundary last)])
    q.1 = Message.endAt last r.channel ∧ Frame (.text r s) q.2 := by
  have h := body_prefix .visible r.channel [] s.toList
  simp only [List.nil_append] at h
  simp only [textWord, Rule.trace_append, h.1, end_body, true_and]
  refine .text (TextOnly.append (text_only _ _ _) (TextOnly.say _ _)) ?_
  intro k
  have a := (body_prefix k r.channel [] s.toList).2.2
  have empty : released routingPrefix [] = "" := rfl
  simp only [List.nil_append, empty, View.select_empty, String.empty_append] at a
  rw [View.collect_append, View.collect_say, a, ← View.select_append, restored, String.ofList_toList]

theorem Message.read_frame (m : Message) (first : Bool) (last : Option End) (ok : m.valid) :
    let y := Rule.trace read (startAt first) (m.frameWord first last)
    y.1 = endAt last m.finalChannel ∧ Frame m y.2 := by
  unfold frameWord
  rw [List.append_assoc _ (textWord _), Rule.trace_append]
  cases m with
  | text r s =>
    simp only [name, read_prefix _ _ (recipient_ok r), route_ok, List.nil_append, body, finalChannel]
    exact read_body r s last
  | tool n fs =>
    obtain ⟨hn, hs⟩ := ok
    obtain ⟨ps, fields, parse⟩ := block_exact n fs hn hs
    have header := simple_recipient n hn.1 hn.2.1
    have route : Grammar.route n = (.tag .block, [.tool n]) := by
      obtain ⟨_,ne,a,b,c,d⟩ := hn
      unfold Grammar.route
      split <;> first | contradiction | rfl
    have tail : Grammar.say .trailing (String.ofList (cut routingPrefix []).2) = [] := rfl
    simp only [name, read_prefix _ _ header, route, body, Rule.trace_append, parse, end_body, tail,
      List.append_nil, finalChannel]
    refine ⟨trivial, ?_⟩
    rw [← fields, ← List.append_assoc]
    exact Frame.tool ..

/-- Each frame resets the header state and leaves no partial UTF-8 scalar.
A nonempty turn ends exactly at the final boundary. -/
theorem read_frames (ms : List Message) (first : Bool) (r : End)
    (nonempty : ms ≠ []) (valid : ∀ m ∈ ms, m.valid) :
    ∃ ch xs, Rule.trace read (Message.startAt first)
      (Rule.trace utf8 [] (Message.render r ms first)).2 =
      (Message.endAt (some r) ch, xs) ∧ Frames ms xs := by
  induction ms generalizing first with
  | nil => contradiction
  | cons m ms ih =>
    have ok := valid m (.head _)
    cases ms with
    | nil =>
      let q := Rule.trace read (Message.startAt first) (m.frameWord first (some r))
      have h := m.read_frame first (some r) ok
      refine ⟨m.finalChannel, q.2, ?_, ?_⟩
      · simp only [Message.render, List.isEmpty_nil, ↓reduceIte, List.append_nil, Message.frame_decode]
        exact Prod.ext h.1 rfl
      · simpa using Frames.cons h.2 .nil
    | cons l ls =>
      obtain ⟨ch,ys,tail,more⟩ := ih false (by simp) (fun x h => valid x (.tail _ h))
      let q := Rule.trace read (Message.startAt first) (m.frameWord first none)
      have h := m.read_frame first none ok
      refine ⟨ch, q.2 ++ ys, ?_, Frames.cons h.2 more⟩
      rw [Message.render]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Rule.trace_append,
        Message.frame_decode, h.1, Message.endAt, tail, q]

end Glimmer.Spec

namespace Glimmer.Spec

/-- No need to see the following header or the end of the turn before
publishing the complete content of every EOM-terminated message. -/
theorem read_eom_frames (ms : List Message) (first : Bool) (valid : ∀ m ∈ ms, m.valid) :
    let g := Rule.trace utf8 [] (Message.renderPrefix ms first)
    ∃ xs, g.1 = [] ∧ Rule.trace read (Message.startAt first) g.2 =
      (Message.startAt (first && ms.isEmpty), xs) ∧ Frames ms xs := by
  induction ms generalizing first with
  | nil => exact ⟨[], rfl, by cases first <;> rfl, .nil⟩
  | cons m ms ih =>
    obtain ⟨ys,desk,tail,frames⟩ := ih false (fun n hn => valid n (.tail _ hn))
    let q := Rule.trace read (Message.startAt first) (m.frameWord first none)
    have h := m.read_frame first none (valid m (.head _))
    refine ⟨q.2 ++ ys, ?_, ?_, Frames.cons h.2 frames⟩
    · simp only [Message.renderPrefix, Rule.trace_append, Message.frame_decode, desk]
    · simp only [Message.renderPrefix, Rule.trace_append, Message.frame_decode, h.1, Message.endAt,
        tail, Bool.false_and, List.isEmpty_cons, Bool.and_false, q]

end Glimmer.Spec
