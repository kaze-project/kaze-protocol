import DeepSeek.Spec.Transcript
import DeepSeek.Proof.Spans
import DeepSeek.Proof.Complete

/-! The grammar and the residual document stay in sync. In particular an
unfinished value cannot be closed as an invocation, a second call cannot
open within it, and a block seal covers a nonempty sequence of closed calls. -/
namespace DeepSeek
namespace Spec
open Kaze
open Grammar

inductive Aligned : Zone → Document → Prop where
  | thinking (r) : Aligned .thinking ⟨r,"",[],.gap,0⟩
  | content (r t) : Aligned .content ⟨r,t,[],.gap,0⟩
  | first (r t) : Aligned (.tag .firstInvoke) ⟨r,t,[],.gap,0⟩
  | next (r t xs) (h : xs ≠ []) : Aligned (.tag .nextInvoke) ⟨r,t,xs,.gap,0⟩
  | call (r t xs inv) : Aligned (.tag .parameter) ⟨r,t,xs,.call inv,0⟩
  | value (r t xs inv p) : Aligned .value ⟨r,t,xs,.value inv p,0⟩
  | block (r t xs) (h : xs ≠ []) : Aligned .afterBlock ⟨r,t,xs,.gap,xs.length⟩

private def Moves (ts : Tools) (d : Document) (y : Scan × List Item) : Prop :=
  Aligned y.1.position (Rule.trace (emit ts) d y.2).1 ∧
    (Rule.trace (emit ts) d y.2).1.transcript = d.transcript ++ y.2.flatMap Item.symbols

private theorem unchanged (ts : Tools) {s : Scan} {d : Document} (h : Aligned s.position d) :
    Moves ts d (s, []) := ⟨h, (List.append_nil _).symm⟩

private theorem send_symbols (k : Span) (s : String) :
    (k.send s).flatMap Item.symbols = match k with
      | .content => (Item.text .content s).symbols
      | .value => (Item.data s).symbols := by
  by_cases h : s = ""
  · subst s; cases k <;> rfl
  · cases k <;> simp [Span.send, String.isEmpty_iff, h]


private theorem close_moves (ts : Tools) (t : Tag) (b : Bool) (s : String)
    {e : Expect} {d : Document} (h : Aligned (.tag e) d) :
    Moves ts d (production e t (closeTag e b s)) := by
  cases h <;> cases b <;> simp only [closeTag]
  all_goals repeat' split
  all_goals simp only [Moves, production, Scan.position, Grammar.error, Rule.trace, emit,
    Nat.max_eq_right (Nat.zero_le _)]
  all_goals refine ⟨?_,?_⟩
  all_goals first
    | (solve | constructor <;> first | assumption | simp)
    | simp_all [Document.transcript, Item.symbols, Current.items, Invocation.partialItems,
        Parameter.partialItems, Invocation.items]

private theorem tag_moves (ts : Tools) (t : Tag) (a : Atom)
    {e : Expect} {d : Document} (h : Aligned (.tag e) d) :
    Moves ts d (production e t (tag e t a)) := by
  unfold tag
  repeat' split
  all_goals first | exact unchanged _ h | exact close_moves _ _ _ _ h

private theorem span_moves (ts : Tools) (k : Span) (xs : Word) (a : Atom)
    {d : Document} (h : Aligned k.zone d) : Moves ts d (extend k xs a) := by
  simp only [extend]
  split <;> simp only [Moves, Scan.position, Rule.trace_append, put_send]
  all_goals cases k <;> cases h <;>
    simp only [Span.boundary, Span.zone, put, Rule.trace, emit] <;> refine ⟨by constructor, ?_⟩
  all_goals simp [List.flatMap_append, send_symbols, Document.transcript, Current.items,
    Invocation.add, Invocation.partialItems, Parameter.items, Parameter.partialItems, Item.symbols]

private theorem finish_moves (ts : Tools) (s : Scan) (r : End) (n : Nat)
    {d : Document} (h : Aligned s.position d) :
    Moves ts d ((stop s.position s.held s.size r n).map .done id) := by
  generalize s.held = held
  generalize s.size = size
  generalize s.position = z at *
  cases h <;> simp only [stop, Moves, Prod.map, id_eq, Scan.position]
  all_goals repeat' split
  all_goals simp only [Rule.trace, put_send] <;> refine ⟨by constructor <;> assumption, ?_⟩
  all_goals simp [put, send_symbols, Document.transcript, Item.symbols, Current.items]

private theorem read_moves (ts : Tools) (s : Scan) (g : Glyph) {d : Document}
    (h : Aligned s.position d) : Moves ts d (read s g) := by
  cases s with
  | done => exact ⟨h, (List.append_nil _).symm⟩
  | thinking =>
    cases h
    cases g
    case' atom a =>
      cases a
      case' marker m => cases m
    all_goals first | refine ⟨Aligned.thinking _, ?_⟩ | refine ⟨Aligned.content .., ?_⟩
    all_goals simp [read, Rule.trace, emit, Document.transcript, Item.symbols, Current.items, Grammar.stop, Scan.position]
  | afterBlock => cases g <;> exact ⟨h,(List.append_nil _).symm⟩
  | tag e t =>
    cases g with
    | atom => exact tag_moves _ _ _ h
    | _ => exact ⟨h,(List.append_nil _).symm⟩
  | history k xs =>
    cases g with
    | atom a =>
      cases k <;> cases a with
      | char => exact span_moves _ _ _ _ h
      | marker m => cases m <;> first | exact ⟨h,(List.append_nil _).symm⟩ | exact span_moves _ _ _ _ h
    | finish => exact finish_moves ts (.history k xs) _ _ h
    | _ => exact ⟨h,(List.append_nil _).symm⟩

theorem aligned_step (ts : Tools) (s : Scan) (g : Glyph) {d : Document}
    (h : Aligned s.position d) :
    Aligned (read s g).1.position (Rule.trace (emit ts) d (read s g).2).1 :=
  (read_moves ts s g h).1

private theorem read_aligned (ts : Tools) (s : Scan) (xs : List Glyph) (d : Document)
    (h : Aligned s.position d) : Moves ts d (Rule.trace read s xs) := by
  induction xs generalizing s d with
  | nil => exact ⟨h,(List.append_nil _).symm⟩
  | cons x xs ih =>
    simp only [Moves, Rule.trace, Rule.trace_append]
    have step := read_moves ts s x h
    have rest := ih _ _ step.1
    exact ⟨rest.1, by rw [rest.2, step.2, List.append_assoc, List.flatMap_append]⟩

theorem aligned (v : Vocab) (ts : Tools) (m : Mode) (xs : List TokenId) (e : Option End) :
    let d := run v ts m xs e
    Aligned d.status.zone d.document := by
  have init : Aligned (start m).position {} := by cases m <;> constructor
  exact (read_aligned ts (start m)
    (Rule.trace utf8 [] (expand v xs ++ terminate e)).2 {} init).1

theorem transcript_exact (v : Vocab) (ts : Tools) (m : Mode) (xs : List TokenId) (e : Option End) :
    (run v ts m xs e).document.transcript = syntaxItems v m xs e := by
  have init : Aligned (start m).position {} := by cases m <;> constructor
  exact (read_aligned ts (start m)
    (Rule.trace utf8 [] (expand v xs ++ terminate e)).2 {} init).2

end Spec

structure Result.Coherent (y : Result) : Prop where
  sealedCount : y.output.sealedCount = if y.status.blockClosed then y.status.closed else 0
  nonempty : y.status.blockClosed = true → y.status.closed > 0
  current : y.status.current = match y.status.zone with
    | .tag .parameter | .value => some y.status.closed
    | _ => none
  privateOnly : y.status.zone = .thinking → y.output.content = "" ∧ y.output.calls.size = 0
  before : y.status.zone = .content → y.output.calls.size = 0

theorem Parser.coherent (v : Vocab) (ts : Tools) (m : Mode) (chunks : List (Array TokenId))
    (e : Option End) : ((new v ts m).collected chunks e).Coherent := by
  rw [collected_correct]
  have h := Spec.aligned v ts m (flatten chunks) e
  dsimp only [Spec.Derivation.result, Spec.Derivation.status] at h ⊢
  generalize (Spec.run v ts m (flatten chunks) e).scan.position = z at h ⊢
  generalize (Spec.run v ts m (flatten chunks) e).document = d at h ⊢
  cases h <;> constructor
  all_goals first | rfl | simp_all [Status.blockClosed, Spec.Document.view, Spec.Document.calls,
    Spec.Document.finished]
  all_goals first | rfl | (intro h; contradiction) | (intro; apply List.length_pos_iff.mpr; assumption)

end DeepSeek
