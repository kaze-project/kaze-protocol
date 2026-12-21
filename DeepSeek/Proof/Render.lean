import DeepSeek.Proof.Tags
import DeepSeek.Proof.Input

namespace DeepSeek.Spec.Template
open Kaze

theorem read_argument (ts : Tools) (r t : String) (xs : List Invocation) (n : Nat)
    (inv : Invocation) (a : Argument) (ha : a.Valid) :
    runWord ts (.tag .parameter .gap, ⟨r,t,xs,.call inv,n⟩) a.render =
      (.tag .parameter .gap, ⟨r,t,xs,.call (inv.add a.toParameter),n⟩) := by
  have hit : closing " parameter" = Span.value.delimiter := rfl
  rw [Argument.render, runWord_append, runWord_append, parameter_open _ _ _ _ _ _ _ ha,
    hit, delimited _ _ .value a.value ha.2.1]
  simp only [Span.boundary, put, Rule.trace, emit, String.empty_append, line_feed]
  rfl

theorem read_arguments (ts : Tools) (r t : String) (xs : List Invocation) (n : Nat)
    (inv : Invocation) (as : List Argument) (h : ∀ a ∈ as, a.Valid) :
    runWord ts (.tag .parameter .gap, ⟨r,t,xs,.call inv,n⟩) (as.flatMap Argument.render) =
      (.tag .parameter .gap, ⟨r,t,xs,
        .call ⟨inv.name, inv.parameters ++ as.map Argument.toParameter⟩,n⟩) := by
  induction as generalizing inv with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, runWord_append, read_argument _ _ _ _ _ _ _ (h a (.head _)),
      ih _ (fun _ hm => h _ (.tail _ hm))]
    simp [Invocation.add]

theorem read_use (ts : Tools) (r t : String) (xs : List Invocation) (n : Nat)
    (e : Expect) (he : e = .firstInvoke ∨ e = .nextInvoke) (u : Use) (hu : u.Valid) :
    runWord ts (.tag e .gap, ⟨r,t,xs,.gap,n⟩) u.render =
      (.tag .nextInvoke .gap, ⟨r,t,xs ++ [u.toInvocation],.gap,n⟩) := by
  rw [Use.render, runWord_append, runWord_append, runWord_append, runWord_append,
    invoke_open _ _ _ _ _ _ he _ hu, line_feed]
  split
  · next empty =>
    rw [line_feed, invoke_close, line_feed, Use.toInvocation, List.isEmpty_iff.mp empty]
    rfl
  · rw [read_arguments _ _ _ _ _ _ _ hu.fields, invoke_close, line_feed]
    rfl

theorem read_more (ts : Tools) (r t : String) (xs : List Invocation)
    (us : List Use) (h : ∀ u ∈ us, u.Valid) :
    runWord ts (.tag .nextInvoke .gap, ⟨r,t,xs,.gap,0⟩) (us.flatMap Use.render) =
      (.tag .nextInvoke .gap, ⟨r,t,xs ++ us.map Use.toInvocation,.gap,0⟩) := by
  induction us generalizing xs with
  | nil => simp
  | cons u us ih =>
    rw [List.flatMap_cons, runWord_append, read_use _ _ _ _ _ _ (.inr rfl) _ (h _ (.head _)),
      ih _ (fun _ hm => h _ (.tail _ hm))]
    simp

theorem read_block (ts : Tools) (r t : String) (u : Use) (us : List Use)
    (h : ∀ a ∈ u :: us, a.Valid) :
    runWord ts (.history .content [], ⟨r,"",[],.gap,0⟩)
      (letters t ++ Message.block (u :: us)) =
      (.afterBlock, ⟨r,t,(u :: us).map Use.toInvocation,.gap,(u :: us).length⟩) := by
  have frame : lf ++ lf ++ opening " calls" = Span.content.delimiter := rfl
  rw [Message.block, frame, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
    runWord_append, runWord_append, runWord_append, delimited _ _ _ _ (plain_literal t)]
  simp only [Span.boundary, put, Rule.trace, spell_letters, String.empty_append]
  rw [line_feed, List.flatMap_cons, runWord_append, read_use _ _ _ _ _ _ (.inl rfl) _ (h u (.head _)),
    read_more _ _ _ _ _ (fun _ hm => h _ (.tail _ hm)), calls_close]
  simp

private theorem read_reasoning (ts : Tools) (xs : List Char) (before : String) :
    runWord ts (.thinking, ⟨before,"",[],.gap,0⟩) (xs.map Atom.char) =
      (.thinking, ⟨before ++ String.ofList xs,"",[],.gap,0⟩) := by
  induction xs generalizing before with
  | nil => simp
  | cons c cs ih =>
    have step : runWord ts (.thinking, ⟨before,"",[],.gap,0⟩) [.char c] =
        (.thinking, ⟨before ++ String.singleton c,"",[],.gap,0⟩) := rfl
    rw [List.map_cons, ← List.singleton_append, runWord_append, step, ih,
      String.ofList_cons, String.append_assoc]

theorem read_initial (ts : Tools) (msg : Message) (m : Mode) :
    runWord ts (start m, {}) (msg.initial m) =
      (.history .content [], ⟨msg.privateText m,"",[],.gap,0⟩) := by
  cases m with
  | chat => rfl
  | thinking =>
    rw [Message.initial, start, runWord_append, letters, read_reasoning,
      String.empty_append, String.ofList_toList]
    rfl

def Message.document (msg : Message) (m : Mode) : Document :=
  ⟨msg.privateText m, msg.content, msg.calls.map Use.toInvocation, .gap, msg.calls.length⟩

def Message.stopped (msg : Message) (r : End) : Scan :=
  .done {zone := if msg.calls.isEmpty then .content else .afterBlock, reason := some r}

theorem read_message (ts : Tools) (msg : Message) (m : Mode) (r : End) (h : msg.Valid) :
    play ts (start m, {}) ((msg.render m).map Glyph.atom ++ [.finish r 0]) =
      (msg.stopped r, msg.document m) := by
  rw [play_append]
  change play ts (runWord ts _ _) _ = _
  rw [Message.render, runWord_append, read_initial, Message.stopped, Message.document]
  cases eq : msg.calls with
  | nil =>
    simp only [Message.block, List.append_nil, runWord, ← play_append,
      close_content, String.empty_append]
    rfl
  | cons u us =>
    unfold Message.Valid at h
    rw [eq] at h
    rw [read_block _ _ _ _ _ h]
    rfl

theorem decode_encoded (w : Word) :
    Rule.trace utf8 [] (w.flatMap encode) = ([], w.map Glyph.atom) := by
  induction w with
  | nil => rfl
  | cons a xs ih =>
    have head : Rule.trace utf8 [] (encode a) = ([], [.atom a]) := by
      cases a with
      | marker => rfl
      | char c => simp [encode, decode_string, letters]
    rw [List.flatMap_cons, Rule.trace_append, head]
    simp [ih]

theorem render_exact (ts : Tools) (msg : Message) (m : Mode) (r : End) (h : msg.Valid) :
    let d := derive ts m (wire msg m r)
    d.bytes = [] ∧ d.scan = msg.stopped r ∧ d.document = msg.document m := by
  have decoded : Rule.trace utf8 [] (wire msg m r) =
      ([], (msg.render m).map Glyph.atom ++ [.finish r 0]) := by
    rw [wire, Rule.trace_append, decode_encoded]
    rfl
  have hp := read_message ts msg m r h
  simp only [derive, decoded]
  exact ⟨trivial, congrArg Prod.fst hp, congrArg Prod.snd hp⟩

end DeepSeek.Spec.Template
