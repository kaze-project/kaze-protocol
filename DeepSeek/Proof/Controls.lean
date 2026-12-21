import DeepSeek.Proof.Shape
import DeepSeek.Proof.Termination

/-!
Channel boundaries must have witnesses in the **original token IDs**.
Ordinary bytes, even in an arbitrary replacement vocabulary, cannot
stand in for thinking or DSML control IDs. In thinking mode no prefix
can reveal content or a call before the end-of-thinking ID.
-/
namespace DeepSeek
namespace Spec.Control
open Kaze
open Grammar
open scoped List

def gate : Mode → List TokenId
  | .thinking => [128822]
  | .chat => []

def block (m : Mode) := gate m ++ [128825]
def call (m : Mode) := block m ++ [128825]

def need (m : Mode) : Zone → List TokenId
  | .thinking => []
  | .content => gate m
  | .tag .firstInvoke => block m
  | _ => call m

/-- Carry the first DSML seen in a content span and the second when
the first invocation's opening tag is in progress. -/
private def progress (m : Mode) : Scan → List TokenId
  | .history .content xs => if .marker .dsml ∈ xs then block m else gate m
  | .tag .firstInvoke (.body ..) => call m
  | s => need m s.position

private def glyph : Glyph → List TokenId
  | .atom (.marker .endThink) => [128822]
  | .atom (.marker .dsml) => [128825]
  | _ => []

private def octet : Octet → List TokenId
  | .marker .endThink => [128822]
  | .marker .dsml => [128825]
  | _ => []

private theorem from_id (v : Vocab) (i : TokenId) :
    (piece v i).flatMap octet <+ [i] := by
  simp only [piece]
  split
  · split
    · simp [List.flatMap_map,octet]
    · exact List.nil_sublist _
  · unfold Vocab.control
    split <;> first | exact List.nil_sublist _ | exact List.Sublist.refl _

private theorem from_ids (v : Vocab) (ids : List TokenId) (e : Option End) :
    (expand v ids ++ terminate e).flatMap octet <+ ids := by
  have tail : (terminate e).flatMap octet = [] := by cases e <;> rfl
  rw [List.flatMap_append,tail,List.append_nil]
  induction ids with
  | nil => exact .refl _
  | cons i is ih =>
    rw [expand,List.flatMap_cons,List.flatMap_append]
    exact (from_id v i).append ih

private theorem decode_step (bs : List UInt8) (o : Octet) :
    (utf8 bs o).2.flatMap glyph <+ octet o := by
  cases o with
  | byte b =>
    simp only [utf8,Prod.map,List.flatMap_map]
    generalize (Glimmer.Spec.scalar (bs ++ [b])).2 = gs
    induction gs with
    | nil => exact List.nil_sublist _
    | cons g _ ih => cases g <;> exact ih
  | marker m => cases bs <;> cases m <;> first | exact List.nil_sublist _ | exact .refl _
  | _ => cases bs <;> exact List.nil_sublist _

private theorem decode_all (bs : List UInt8) (os : List Octet) :
    (Rule.trace utf8 bs os).2.flatMap glyph <+ os.flatMap octet := by
  induction os generalizing bs with
  | nil => exact .refl _
  | cons o os ih =>
    simp only [Rule.trace,List.flatMap_append,List.flatMap_cons]
    exact (decode_step bs o).append (ih _)

private theorem base (m : Mode) (s : Scan) : need m s.position <+ progress m s := by
  cases s with
  | history k xs =>
    cases k with
    | value => exact .refl _
    | content =>
      rw [progress]
      split <;> first | exact List.sublist_append_left _ _ | exact .refl _
  | tag e t =>
    cases e <;> cases t <;> first | exact .refl _ | exact List.sublist_append_left _ _
  | _ => exact .refl _

private theorem enough (m : Mode) (s : Scan) (more : List TokenId) :
    progress m s <+ call m ++ more := by
  have less : block m <+ call m := List.sublist_append_left ..
  have small : gate m <+ call m := (List.sublist_append_left _ _).trans less
  apply List.Sublist.trans _ (List.sublist_append_left _ _)
  unfold progress need
  repeat' split
  all_goals first | exact .refl _ | exact List.nil_sublist _ | exact small | exact less

private theorem opener (xs : Word) (h : Span.content.matched (cut .content xs).2 = true) :
    Atom.marker .dsml ∈ xs := by
  have mem : Atom.marker .dsml ∈ (cut .content xs).2 := by
    simp only [Span.matched,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with h|h <;> simp [h,framedStart,callsStart]
  exact (cut_join .content xs) ▸ List.mem_append_right _ mem

private theorem append_content (m : Mode) (xs : Word) (a : Atom) :
    progress m (extend .content xs a).1 <+
      progress m (.history .content xs) ++ glyph (.atom a) := by
  have after : progress m (extend .content xs a).1 =
      progress m (.history .content (xs ++ [a])) := by
    simp only [extend]
    split
    · next ok => simp [progress,opener _ ok,Span.boundary,Scan.position,need]
    · rfl
  rw [after,progress,progress]
  by_cases mem : Atom.marker .dsml ∈ xs
  · simp [mem]
  · cases a with
    | char => simp [mem,glyph]
    | marker mk => cases mk <;> simp [mem,glyph,block]

private theorem first_tag (m : Mode) (t : Tag) (a : Atom) :
    progress m (read (.tag .firstInvoke t) (.atom a)).1 <+
      progress m (.tag .firstInvoke t) ++ glyph (.atom a) := by
  cases t with
  | body => exact enough ..
  | _ =>
    simp only [read,Grammar.tag]
    repeat' split
    all_goals first | contradiction | exact List.sublist_append_left (block m) _ | exact .refl _

private theorem advance (m : Mode) (s : Scan) (g : Glyph) :
    progress m (read s g).1 <+ progress m s ++ glyph g := by
  have same := (base m s).trans (List.sublist_append_left _ (glyph g))
  cases s with
  | done => exact List.sublist_append_left _ _
  | thinking =>
    cases g with
    | atom a =>
      cases a with
      | char => exact List.nil_sublist _
      | marker mk =>
        cases mk <;> cases m <;> first | exact List.nil_sublist _ | exact .refl _
    | _ => exact List.nil_sublist _
  | history k xs =>
    cases k with
    | value => exact enough ..
    | content =>
      cases g with
      | atom a =>
        cases a with
        | char => exact append_content ..
        | marker mk =>
          cases mk <;> first | exact same | exact append_content ..
      | finish =>
        simp only [read,Scan.position,Span.zone,stop,Prod.map,id_eq]
        split <;> exact same
      | _ => exact same
  | tag e t =>
    cases e with
    | firstInvoke => cases g <;> first | exact first_tag .. | exact same
    | _ => exact enough ..
  | afterBlock => exact enough ..

private theorem trace (m : Mode) (s : Scan) (gs : List Glyph) :
    progress m (Rule.trace read s gs).1 <+ progress m s ++ gs.flatMap glyph := by
  induction gs generalizing s with
  | nil => simp [Rule.trace]
  | cons g gs ih =>
    rw [Rule.trace,List.flatMap_cons,← List.append_assoc]
    exact (ih _).trans ((advance m s g).append_right _)

/-- A subsequence of dedicated IDs in the required order is necessary
for reaching a given zone, including a terminal or fault in that zone. -/
theorem witnesses (v : Vocab) (ts : Tools) (m : Mode) (ids : List TokenId) (e : Option End) :
    need m (run v ts m ids e).status.zone <+ ids := by
  let os := expand v ids ++ terminate e
  let gs := (Rule.trace utf8 [] os).2
  have h := (base m _).trans (trace m (start m) gs)
  have init : progress m (start m) = [] := by cases m <;> rfl
  rw [init,List.nil_append] at h
  exact h.trans ((decode_all [] os).trans (from_ids v ids e))

end Spec.Control

namespace Parser
open Spec.Control
open scoped List

variable (v : Vocab) (ts : Tools) (chunks : List (Array TokenId)) (e : Option End)

/-- Without a dedicated thinking terminator even a structural DSML block
in the private text cannot produce visible output or a tool call. -/
theorem before_endThink (absent : 128822 ∉ flatten chunks) :
    let y := (new v ts .thinking).collected chunks e
    y.status.zone = .thinking ∧ y.output.content = "" ∧ y.output.calls.size = 0 := by
  have reach := witnesses v ts .thinking (flatten chunks) e
  have zone : ((new v ts .thinking).collected chunks e).status.zone = .thinking := by
    rw [collected_correct]
    change (Spec.run v ts .thinking (flatten chunks) e).status.zone = _
    generalize (Spec.run v ts .thinking (flatten chunks) e).status.zone = z at *
    apply Classical.byContradiction
    intro ne
    apply absent
    apply reach.subset
    cases z with
    | thinking => contradiction
    | tag k => cases k <;> exact .head _
    | _ => exact .head _
  exact ⟨zone,(coherent v ts .thinking chunks e).privateOnly zone⟩

/-- A call needs two dedicated DSML IDs in order, both after the
end-of-thinking ID if the prompt started in thinking mode. -/
theorem call_controls (m : Mode)
    (found : ((new v ts m).collected chunks e).output.calls.size > 0) :
    (if m = .thinking then [128822,128825,128825] else [128825,128825]) <+ flatten chunks := by
  rw [collected_correct] at found
  have reach := witnesses v ts m (flatten chunks) e
  have shape := Spec.aligned v ts m (flatten chunks) e
  change Spec.Aligned (Spec.run v ts m (flatten chunks) e).status.zone
    (Spec.run v ts m (flatten chunks) e).document at shape
  change ((Spec.run v ts m (flatten chunks) e).document.view ts).calls.size > 0 at found
  generalize (Spec.run v ts m (flatten chunks) e).document = d at *
  generalize (Spec.run v ts m (flatten chunks) e).status.zone = z at *
  cases shape
  all_goals first | (cases m <;> exact reach) | simp [Spec.Document.size,
    Spec.Document.index,Spec.Document.currentIndex] at found

private theorem config (p : Parser) :
    (p.deliver chunks none).1.vocab = p.vocab ∧ (p.deliver chunks none).1.tools = p.tools := by
  induction chunks generalizing p with
  | nil => exact ⟨rfl,rfl⟩
  | cons a _ ih => exact ih (p.feed a).1

private theorem pending (p : Parser) (zone : p.status.zone = .thinking)
    (live : p.status.terminal = false) (ready : p.status.heldBytes = 0)
    (empty : p.status.closed = 0) (current : p.status.current = none) :
    p = new p.vocab p.tools .thinking := by
  obtain ⟨vocab,tools,u,r,w⟩ := p
  simp only [status] at *
  have think : r = .thinking := by
    cases r with
    | span k => cases k <;> contradiction
    | done => contradiction
    | _ => first | rfl | contradiction
  subst r
  have utf : u = .ready := by cases u <;> first | rfl | contradiction
  have writer : w = .between 0 := by
    cases w with
    | call => contradiction
    | between => exact congrArg _ empty
  subst u w
  rfl

theorem thinking_reset (absent : 128822 ∉ flatten chunks)
    (live : ((new v ts .thinking).collected chunks none).status.terminal = false)
    (ready : ((new v ts .thinking).collected chunks none).status.heldBytes = 0) :
    ((new v ts .thinking).deliver chunks none).1.feed #[128822] = (new v ts .chat,#[]) := by
  have h := before_endThink v ts chunks none absent
  have cur := (coherent v ts .thinking chunks none).current
  have count := (counts_exact v ts .thinking chunks none).1
  rw [h.1] at cur
  rw [h.2.2,cur] at count
  have empty : ((new v ts .thinking).collected chunks none).status.closed = 0 := by
    simpa using count.symm
  have reset := pending ((new v ts .thinking).deliver chunks none).1 h.1 live ready empty cur
  have cfg := config chunks (new v ts .thinking)
  rw [reset,cfg.1,cfg.2]
  rfl

/-- Once a valid scalar boundary and end-of-thinking ID have been
reached, every future packet is exactly that of a fresh chat stream. -/
theorem private_prefix (absent : 128822 ∉ flatten chunks)
    (live : ((new v ts .thinking).collected chunks none).status.terminal = false)
    (ready : ((new v ts .thinking).collected chunks none).status.heldBytes = 0)
    (more : List (Array TokenId)) :
    let a := (new v ts .thinking).deliver chunks none
    let b := (new v ts .chat).deliver more e
    (new v ts .thinking).deliver (chunks ++ #[128822] :: more) e = (b.1,a.2 ++ b.2) := by
  rw [deliver_append]
  simp only [deliver,thinking_reset v ts chunks absent live ready,Array.empty_append]

end Parser

namespace Spec.Control
open Kaze

private theorem remains (s : Scan) (g : Glyph) (zone : s.position = .thinking)
    (h : 128822 ∉ glyph g) : (read s g).1.position = .thinking ∧
      ∀ a ∈ (read s g).2, ∃ text, a = .text .reasoning text := by
  cases s with
  | done => exact ⟨zone,by simp [read]⟩
  | history k => cases k <;> contradiction
  | thinking =>
    cases g
    case' atom a =>
      cases a
      case' marker m => cases m
    all_goals first | contradiction | exact ⟨rfl,by simp [read,Grammar.stop,Scan.position]⟩
  | _ => contradiction

private theorem private_trace (s : Scan) (gs : List Glyph) (zone : s.position = .thinking)
    (h : 128822 ∉ gs.flatMap glyph) :
    ∀ a ∈ (Rule.trace read s gs).2, ∃ text, a = .text .reasoning text := by
  induction gs generalizing s with
  | nil => simp [Rule.trace]
  | cons g gs ih =>
    simp only [List.flatMap_cons,List.mem_append,not_or] at h
    have step := remains s g zone h.1
    simp only [Rule.trace,List.mem_append]
    exact fun a ha => ha.elim (step.2 a) (ih _ step.1 h.2 a)

theorem private_log (v : Vocab) (ts : Tools) (ids : List TokenId) (e : Option End)
    (absent : 128822 ∉ ids) :
    ∀ a ∈ (run v ts .thinking ids e).events, ∃ text, a = .text .reasoning text := by
  let os := expand v ids ++ terminate e
  let gs := (Rule.trace utf8 [] os).2
  have no : 128822 ∉ gs.flatMap glyph :=
    fun h => absent (((decode_all [] os).trans (from_ids v ids e)).subset h)
  have emit_only (d : Document) (xs : List Item)
      (all : ∀ a ∈ xs, ∃ text, a = .text .reasoning text) :
      ∀ a ∈ (Rule.trace (emit ts) d xs).2, ∃ text, a = .text .reasoning text := by
    induction xs generalizing d with
    | nil => simp [Rule.trace]
    | cons x xs ih =>
      obtain ⟨s,rfl⟩ := all x (.head _)
      simp only [Rule.trace,emit,List.singleton_append,List.mem_cons]
      intro a ha
      rcases ha with rfl | ha
      · exact ⟨s,rfl⟩
      exact ih _ (fun y hy => all y (.tail _ hy)) a ha
  exact emit_only {} _ (private_trace .thinking gs rfl no)

end Spec.Control

namespace Parser

private def keepPrivate (ok : Bool) (e : Event) : Bool :=
  match e with
  | .text .reasoning _ => ok
  | _ => false

private theorem private_iff (es : List Event) (b : Bool) :
    es.foldl keepPrivate b = true ↔ b = true ∧ ∀ x ∈ es, ∃ s, x = .text .reasoning s := by
  induction es generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    cases x with
    | text ch => cases ch <;> simp [keepPrivate]
    | _ => simp [keepPrivate]

/-- Applies to actual, unnormalized packets, including a potential
final flush. No event on any other channel is possible. -/
theorem private_events (v : Vocab) (ts : Tools) (chunks : List (Array TokenId)) (e : Option End)
    (absent : 128822 ∉ flatten chunks) :
    ∀ a ∈ ((new v ts .thinking).deliver chunks e).2, ∃ s, a = .text .reasoning s := by
  have compat : Compatible keepPrivate := by
    intro b r x y
    cases r with
    | text ch => cases ch <;> rfl
    | data => rfl
  have h := (foldChunks_correct v ts .thinking keepPrivate true chunks e).2
  rw [← replay_deliver (new v ts .thinking) keepPrivate compat] at h
  simp only [replay,← Array.foldl_toList] at h
  have all := (private_iff _ true).mpr ⟨rfl,Spec.Control.private_log v ts _ e absent⟩
  rw [← h] at all
  simpa using ((private_iff _ _).mp all).2

end Parser

namespace Spec.Control
open Kaze

private def Visible (ts : Tools) (d : Document) (q : Scan × List Item) :=
  q.1.position ≠ .thinking ∧ (Rule.trace (emit ts) d q.2).1.reasoning = d.reasoning

private theorem visible_step (ts : Tools) (s : Scan) (g : Glyph) (d : Document)
    (vis : s.position ≠ .thinking) : Visible ts d (read s g) := by
  cases s with
  | thinking => contradiction
  | done => exact ⟨vis,rfl⟩
  | afterBlock => cases g <;> exact ⟨vis,rfl⟩
  | tag e t =>
    cases g with
    | atom a =>
      change Visible ts d (production e t _)
      generalize Grammar.tag e t a = p
      obtain ⟨r,y,xs,cur,n⟩ := d
      cases p <;> cases cur <;> exact ⟨by intro h; contradiction,rfl⟩
    | _ => exact ⟨vis,rfl⟩
  | history k xs =>
    have span (a : Atom) : Visible ts d (extend k xs a) := by
      obtain ⟨r,y,arch,cur,n⟩ := d
      simp only [extend,Visible]
      split <;>
        simp only [Rule.trace_append,put_send] <;> cases k <;> cases cur <;>
        exact ⟨by intro h; contradiction,rfl⟩
    cases g with
    | finish =>
      cases k <;> simp only [read,Scan.position,Span.zone,Grammar.stop,Prod.map,id_eq,Visible]
      all_goals repeat' split
      all_goals (try simp only [put_send]) <;> exact ⟨vis,rfl⟩
    | atom a =>
      cases k <;> cases a with
      | char => exact span _
      | marker mk => cases mk <;> first | exact ⟨vis,rfl⟩ | exact span _
    | _ => exact ⟨vis,rfl⟩

private theorem visible_trace (ts : Tools) (s : Scan) (d : Document)
    (vis : s.position ≠ .thinking) (gs : List Glyph) : Visible ts d (Rule.trace read s gs) := by
  induction gs generalizing s d with
  | nil => exact ⟨vis,rfl⟩
  | cons g gs ih =>
    have step := visible_step ts s g d vis
    have rest := ih _ (Rule.trace (emit ts) d (read s g).2).1 step.1
    simp only [Visible,Rule.trace,Rule.trace_append]
    exact ⟨rest.1,rest.2.trans step.2⟩

theorem no_reasoning (v : Vocab) (ts : Tools) (ids : List TokenId) (e : Option End) :
    (run v ts .chat ids e).document.reasoning = "" :=
  (visible_trace ts (start .chat) {} (by intro h; contradiction)
    (Rule.trace utf8 [] (expand v ids ++ terminate e)).2).2

end Spec.Control

namespace Parser

variable (v : Vocab) (ts : Tools) (chunks : List (Array TokenId)) (e : Option End)

theorem chat_no_reasoning :
    ((new v ts .chat).collected chunks e).output.reasoning = "" := by
  rw [collected_correct]
  exact Spec.Control.no_reasoning ..

private def prepend (r : String) (o : Output) := {o with reasoning := r ++ o.reasoning}

private theorem consume_prepend (r : String) (es : Array Event) :
    Output.consume {reasoning := r} es = prepend r (Output.consume {} es) := by
  have one (o : Output) (a : Event) :
      (prepend r o).add a = prepend r (o.add a) := by
    cases a with
    | text c => cases c <;> simp [prepend, Output.add, String.append_assoc]
    | _ => rfl
  have many (o : Output) (xs : List Event) :
      xs.foldl Output.add (prepend r o) = prepend r (xs.foldl Output.add o) := by
    induction xs generalizing o with
    | nil => rfl
    | cons a xs ih => rw [List.foldl_cons,one,ih]; rfl
  rw [Output.consume,Output.consume,← Array.foldl_toList,← Array.foldl_toList,← many]
  simp [prepend]

/-- A decomposition of the actual result across *any* packetization.
The reasoning prefix is private. The entire visible result and status
are determined by the suffix starting after the dedicated terminator. -/
theorem split_turn (absent : 128822 ∉ flatten chunks)
    (live : ((new v ts .thinking).collected chunks none).status.terminal = false)
    (ready : ((new v ts .thinking).collected chunks none).status.heldBytes = 0)
    (more all : List (Array TokenId))
    (ids : flatten all = flatten chunks ++ 128822 :: flatten more) :
    let a := (new v ts .thinking).collected chunks none
    let b := (new v ts .chat).collected more e
    (new v ts .thinking).collected all e =
      {b with output := {b.output with reasoning := a.output.reasoning}} := by
  let p := new v ts .thinking
  let q := new v ts .chat
  let a := p.deliver chunks none
  let b := q.deliver more e
  have eq : flatten all = flatten (chunks ++ #[128822] :: more) := by rw [ids]; simp [flatten]
  rw [(chunk_invariant v ts .thinking _ _ e eq).1]
  have early := before_endThink v ts chunks none absent
  have seals := (coherent v ts .thinking chunks none).sealedCount
  rw [Status.blockClosed,early.1] at seals
  have only : Output.consume {} a.2 = {reasoning := (Output.consume {} a.2).reasoning} := by
    have text : (Output.consume {} a.2).content = "" := early.2.1
    have sz : (Output.consume {} a.2).calls.size = 0 := early.2.2
    have noSeal : (Output.consume {} a.2).sealedCount = 0 := seals
    generalize Output.consume {} a.2 = o at *
    obtain ⟨r,t,c,k⟩ := o
    simp only at text sz noSeal
    rw [text,Array.size_eq_zero_iff.mp sz,noSeal]
  have empty : (Output.consume {} b.2).reasoning = "" := chat_no_reasoning v ts more e
  change p.collected (chunks ++ #[128822] :: more) e =
    ⟨{(Output.consume {} b.2) with reasoning := (Output.consume {} a.2).reasoning},b.1.status⟩
  have parts : p.deliver (chunks ++ #[128822] :: more) e = (b.1,a.2 ++ b.2) :=
    private_prefix v ts chunks e absent live ready more
  rw [collected,parts]
  simp only [Output.consume,Array.foldl_append]
  change Result.mk (Output.consume (Output.consume {} a.2) b.2) b.1.status = _
  rw [only,consume_prepend,prepend,empty,String.append_empty]
  rfl

end Parser
end DeepSeek
