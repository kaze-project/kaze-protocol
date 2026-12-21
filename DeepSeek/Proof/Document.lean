import DeepSeek.Proof.Writer
import Glimmer.Proof.JsonText

/-! Reading a whole document and appending deltas have the same observation,
including the unfinished field, the order of diagnostics and the close bit. -/
namespace DeepSeek.Spec
open Kaze
open Glimmer (Hint)

private theorem intercalate_one (xs : List String) (x : String) :
    String.intercalate ", " (xs ++ [x]) =
    String.intercalate ", " xs ++ (if xs.isEmpty then "" else ", ") ++ x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp [String.intercalate_cons_cons]
    | cons b ys =>
      simp only [List.cons_append, String.intercalate_cons_cons, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, String.append_assoc] at ih ⊢
      rw [ih]

private theorem body_add (root : Json) (s : Summary) (p : Parameter) :
    (s.add root p).body =
    if s.keys.contains p.key then s.body
    else s.body ++ (if s.keys.isEmpty then "" else ", ") ++
      (p.member (Glimmer.Schema.property root p.key).hint).text := by
  unfold Summary.add
  split
  · rfl
  · simp only [Summary.body, List.map_append, List.map_cons, List.map_nil, intercalate_one,
      Summary.keys, List.isEmpty_map, String.append_assoc]

private theorem partial_empty (k : String) (f : Flag) (h : Hint) :
    (Parameter.mk k f "").partialValue h = (f.encoding h).beginQuote := by
  simp only [Parameter.partialValue]
  cases f.encoding h <;> simp [Encoding.beginQuote]

private theorem partial_append (p : Parameter) (h : Hint) (s : String) :
    ({p with raw := p.raw ++ s} : Parameter).partialValue h =
    p.partialValue h ++ (p.flag.encoding h).fragment s := by
  simp only [Parameter.partialValue]
  cases p.flag.encoding h <;> simp [Encoding.fragment, Glimmer.JsonText.escape_append,
    String.append_assoc]

private theorem partial_done (p : Parameter) (h : Hint) :
    p.partialValue h ++ (match p.flag.encoding h with
      | .quoted => "\""
      | .verbatim => ""
      | .infer => (p.member h).value) = (p.member h).value := by
  unfold Parameter.partialValue Parameter.member
  cases p.flag.encoding h <;> simp [Glimmer.JsonText.quote]

private theorem modify_last (cs : Array Call) (c : Call) (f : Call → Call) :
    (cs.push c).modify cs.size f = cs.push (f c) := by
  apply Array.ext_getElem?
  intro i
  by_cases e : cs.size = i
  · subst i; rw [Array.getElem?_modify]; simp
  · simp [Array.getElem?_modify, Array.getElem?_push, e, Ne.symm e]

private def archive (ts : Tools) (xs : List Invocation) : Array Call :=
  (xs.mapIdx (Invocation.snapshot ts)).toArray

private theorem archive_eq (ts : Tools) (xs : List Invocation) :
    archive ts xs = (xs.mapIdx (Invocation.snapshot ts)).toArray := rfl

private theorem change_last (ts : Tools) (xs : List Invocation) (c : Call) (f : Call → Call) :
    ((archive ts xs).push c).modify xs.length f = (archive ts xs).push (f c) := by
  simpa [archive] using modify_last (archive ts xs) c f

private theorem archive_push (ts : Tools) (xs : List Invocation) (inv : Invocation) :
    archive ts (xs ++ [inv]) = (archive ts xs).push (Invocation.snapshot ts xs.length inv) := by
  simp [archive, List.mapIdx_append]

private theorem field_open (ts : Tools) (i : Nat) (inv : Invocation) (k : String) (f : Flag) :
    ((inv.summary ts).waiting i (inv.info ts)).record (opening ts i inv k f) =
    (inv.summary ts).inValue i (inv.info ts) (inv.root ts) ⟨k, f, ""⟩ := by
  simp only [opening, Summary.inValue]
  split <;> simp [Call.record, Summary.waiting, Event.arguments, Event.issues,
    Summary.fieldIssues, partial_empty, String.append_assoc]

private theorem field_data (ts : Tools) (i : Nat) (inv : Invocation) (p : Parameter) (s : String)
    (h : ¬(inv.summary ts).keys.contains p.key = true) :
    let enc := p.flag.encoding (Glimmer.Schema.property (inv.root ts) p.key).hint
    ((inv.summary ts).inValue i (inv.info ts) (inv.root ts) p).record (.data i enc s) =
    (inv.summary ts).inValue i (inv.info ts) (inv.root ts) {p with raw := p.raw ++ s} := by
  simp only [Summary.inValue, h]
  simp [Call.record, Event.arguments, Event.issues, partial_append,
    Summary.fieldIssues, String.append_assoc]

private theorem field_end (ts : Tools) (i : Nat) (inv : Invocation) (p : Parameter)
    (h : ¬(inv.summary ts).keys.contains p.key = true) :
    let hint := (Glimmer.Schema.property (inv.root ts) p.key).hint
    let m := p.member hint
    let tail := match p.flag.encoding hint with
      | .quoted => "\""
      | .verbatim => ""
      | .infer => m.value
    ((inv.summary ts).inValue i (inv.info ts) (inv.root ts) p).record
      (.endField i p.key m.kind tail (m.kind.any (fun t => !Hint.admits hint t))) =
    ((inv.add p).summary ts).waiting i (inv.info ts) := by
  simp only [Invocation.summary_add, Summary.waiting, body_add, Summary.inValue, h, ↓reduceIte,
    Call.record, Bool.false_eq_true, Event.arguments, Event.issues, String.append_assoc,
    Member.text, Parameter.member_key]
  rw [partial_done]
  simp only [Summary.add, h]
  simp

private theorem field_repeat (ts : Tools) (i : Nat) (inv : Invocation) (p : Parameter)
    (h : (inv.summary ts).keys.contains p.key = true) :
    (inv.summary ts).inValue i (inv.info ts) (inv.root ts) p =
    ((inv.add p).summary ts).waiting i (inv.info ts) := by
  simp only [Summary.inValue, h, Invocation.summary_add, Summary.waiting, Summary.add, Summary.body, ↓reduceIte]

private theorem closed (ts : Tools) (i : Nat) (inv : Invocation) :
    let s := inv.summary ts
    (s.waiting i (inv.info ts)).record (.close i s.valid (s.missing (inv.root ts))) =
      Invocation.snapshot ts i inv := by
  simp [Summary.waiting, Call.record, Event.arguments, Event.issues, Invocation.snapshot,
    Summary.closed]

theorem view_step (ts : Tools) (d : Document) (x : Item) :
    (emit ts d x).2.foldl Output.add (d.view ts) = (emit ts d x).1.view ts := by
  obtain ⟨r,t,xs,c,n⟩ := d
  cases c with
  | gap =>
    cases x with
    | text ch => cases ch <;> rfl
    | _ => rfl
  | call inv =>
    cases x with
    | text ch => cases ch <;> rfl
    | parameter k f =>
      have e := field_open ts xs.length inv k f
      simp only [emit, List.foldl_cons, List.foldl_nil, Document.view, Document.calls,
        Document.index, Document.finished, ← archive_eq]
      generalize ho : opening ts xs.length inv k f = o at e ⊢
      have shape : o = .duplicate xs.length k ∨
          ∃ enc first extra, o = .field xs.length k f enc first extra := by
        rw [← ho]
        simp only [opening]
        split
        · exact .inl rfl
        · exact .inr ⟨_,_,_,rfl⟩
      rcases shape with rfl | ⟨_,_,_,rfl⟩ <;> simp only [Output.add, change_last, e]
    | endInvoke =>
      simp only [emit, List.foldl_cons, List.foldl_nil, Document.view, Document.calls,
        Document.index, Document.finished, ← archive_eq, Output.add, change_last, closed,
        archive_push]
    | _ => rfl
  | value inv p =>
    cases x with
    | text ch => cases ch <;> rfl
    | data s =>
      simp only [emit, payload, Document.view, Document.calls, Document.index, Document.finished,
        ← archive_eq]
      split
      · next h => simp only [List.foldl_nil, Summary.inValue, h, ↓reduceIte]
      · next h => simp only [List.foldl_cons, List.foldl_nil, Output.add, change_last,
          field_data ts xs.length inv p s h]
    | endParameter =>
      simp only [emit, ending, Document.view, Document.calls, Document.index, Document.finished,
        ← archive_eq, Invocation.info_add]
      split
      · next h => simp only [List.foldl_nil, field_repeat _ _ _ _ h]
      · next h =>
          simp only [List.foldl_cons, List.foldl_nil, Output.add, change_last]
          exact congrArg (fun c => Output.mk r t ((archive ts xs).push c) n)
            (field_end ts xs.length inv p h)
    | _ => rfl

theorem view_trace (ts : Tools) (d : Document) (xs : List Item) :
    (Rule.trace (emit ts) d xs).2.foldl Output.add (d.view ts) =
      (Rule.trace (emit ts) d xs).1.view ts := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    simp only [Rule.trace, List.foldl_append, view_step, ih]

end DeepSeek.Spec
