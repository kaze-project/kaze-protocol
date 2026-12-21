import DeepSeek.Proof.Provenance
import DeepSeek.Proof.Bounds

/-! Exact live latency, from the entire decoded current span to a real
caller. This links the numerical lookahead bound to the text actually
released. No canonical-template or well-formedness assumption is needed. -/
namespace DeepSeek
namespace Spec
open Kaze

def Released : Scan → Document → Prop
  | .history .content w, d => d.content = released .content w
  | .history .value w, d =>
    ∃ inv p, d.current = .value inv p ∧ p.raw = released .value w
  | _, _ => True

private def Ready (ts : Tools) (d : Document) (y : Scan × List Item) : Prop :=
  Released y.1 (Rule.trace (emit ts) d y.2).1

private theorem ready_span (ts : Tools) (k : Span) (w : Word) (a : Atom)
    {d : Document} (h : Released (.history k w) d) :
    Ready ts d (extend k w a) := by
  simp only [Ready, extend]
  split
  · trivial
  · rw [put_send]
    cases k with
    | content =>
      change d.content ++ _ = _
      change d.content = _ at h
      rw [h, released_push]
    | value =>
      obtain ⟨inv,p,hc,raw⟩ := h
      simp only [Released, put, hc, Current.value.injEq]
      simp [raw, released_push]
      exact ⟨_,_,⟨rfl,rfl⟩,rfl⟩

private theorem ready_tag (ts : Tools) (t : Grammar.Tag) (a : Atom)
    {e : Expect} {d : Document} (h : Aligned (.tag e) d) :
    Ready ts d (production e t (Grammar.tag e t a)) := by
  unfold Grammar.tag
  repeat' split
  all_goals try trivial
  all_goals cases h <;> simp only [Grammar.closeTag]
  all_goals repeat' split
  all_goals first | trivial | exact ⟨_,_,rfl,rfl⟩

private theorem ready_step (ts : Tools) (s : Scan) (g : Glyph) (d : Document)
    (h : Aligned s.position d) (ok : Released s d) : Ready ts d (read s g) := by
  cases s with
  | done => trivial
  | afterBlock => cases g <;> trivial
  | thinking =>
    cases h
    cases g with
    | atom a =>
      cases a with
      | char => trivial
      | marker m => cases m <;> first | trivial | rfl
    | _ => trivial
  | tag e t =>
    cases g with
    | atom => exact ready_tag _ _ _ h
    | _ => trivial
  | history k w =>
    cases g with
    | atom a =>
      cases k <;> cases a with
      | char => exact ready_span _ _ _ _ ok
      | marker m => cases m <;> first | trivial | exact ready_span _ _ _ _ ok
    | _ => trivial

private theorem ready_word (ts : Tools) (s : Scan) (xs : List Glyph) (d : Document)
    (h : Aligned s.position d) (ok : Released s d) :
    Ready ts d (Rule.trace read s xs) := by
  induction xs generalizing s d with
  | nil => exact ok
  | cons x xs ih =>
    simp only [Ready, Rule.trace, Rule.trace_append]
    exact ih _ _ (aligned_step ts s x h) (ready_step ts s x d h ok)

theorem release_exact (v : Vocab) (ts : Tools) (m : Mode) (ids : List TokenId) (e : Option End) :
    let d := run v ts m ids e
    Released d.scan d.document := by
  have init : Aligned (start m).position {} := by cases m <;> constructor
  have ok : Released (start m) {} := by cases m <;> first | trivial | rfl
  exact ready_word ts (start m) (Rule.trace utf8 [] (expand v ids ++ terminate e)).2 {} init ok


/-- A statement about finite words, with no mention of the cut algorithm.
Every remaining delimiter possibility is contained in the withheld suffix. -/
def Timely (k : Span) (w : Word) (out : String) (held : Nat) : Prop :=
  ∃ sent rest, w = sent ++ rest ∧ out = spell sent ∧ held = rest.length ∧
    k.candidate rest = true ∧ ∀ suffix, suffix <:+ w → k.candidate suffix = true → suffix <:+ rest

theorem timely (k : Span) (w : Word) :
    Timely k w (released k w) (cut k w).2.length :=
  ⟨_,_, (cut_join k w).symm, rfl, rfl, possible .., fun _ hs hp => longest k hs hp⟩

theorem content_timely (d : Derivation) (ok : Released d.scan d.document)
    (live : d.status.terminal = false) (zone : d.status.zone = .content) :
    ∃ w, d.scan = .history .content w ∧ Timely .content w d.document.content d.status.heldAtoms := by
  simp only [Derivation.status] at *
  cases h : d.scan with
  | history k w =>
    rw [h] at ok zone
    cases k with
    | content => exact ⟨w,rfl,ok.symm ▸ timely .content w⟩
    | value => contradiction
  | _ => simp [h, Scan.position, Scan.terminal] at live zone

theorem preview_timely (d : Derivation) (ok : Released d.scan d.document)
    (live : d.status.terminal = false) (zone : d.status.zone = .value)
    {inv : Invocation} {p : Parameter} (cur : d.document.current = .value inv p) :
    ∃ w, d.scan = .history .value w ∧ Timely .value w p.raw d.status.heldAtoms := by
  simp only [Derivation.status] at *
  cases h : d.scan with
  | history k w =>
    rw [h] at ok zone
    cases k with
    | content => contradiction
    | value =>
      obtain ⟨_,_,current,raw⟩ := ok
      rw [cur] at current
      cases current
      exact ⟨w,rfl,raw.symm ▸ timely .value w⟩
  | _ => simp [h, Scan.position, Scan.terminal] at live zone

end Spec

namespace Parser
variable (v : Vocab) (ts : Tools) (m : Mode) (chunks : List (Array TokenId)) (e : Option End)

/-- Exact latency for the live content channel on any token prefix. -/
theorem content_timely
    (live : ((new v ts m).collected chunks e).status.terminal = false)
    (zone : ((new v ts m).collected chunks e).status.zone = .content) :
    let y := (new v ts m).collected chunks e
    y.status.heldAtoms ≤ 10 ∧ ∃ w, (Spec.run v ts m (flatten chunks) e).scan = .history .content w ∧
      Spec.Timely .content w y.output.content y.status.heldAtoms := by
  refine ⟨(lookahead_bound v ts m chunks e).2.1 zone, ?_⟩
  rw [collected_correct] at live zone ⊢
  exact Spec.content_timely _ (Spec.release_exact v ts m _ e) live zone

/-- Includes the verbatim JSON path. The bound concerns raw value data,
irrespective of whether a caller asks to materialize the final arguments. -/
theorem preview_timely
    (live : ((new v ts m).collected chunks e).status.terminal = false)
    {i : Nat} {c : Call} {p : Preview}
    (found : ((new v ts m).collected chunks e).output.calls[i]? = some c) (hp : c.preview = some p) :
    let y := (new v ts m).collected chunks e
    y.status.heldAtoms ≤ 13 ∧ ∃ w, (Spec.run v ts m (flatten chunks) e).scan = .history .value w ∧
      Spec.Timely .value w p.raw y.status.heldAtoms := by
  have zone := (preview_source v ts m chunks e i c p found hp).1
  refine ⟨(lookahead_bound v ts m chunks e).2.2.1 zone, ?_⟩
  rw [collected_correct] at live zone found ⊢
  let d := Spec.run v ts m (flatten chunks) e
  obtain ⟨_,_,cur,_⟩ := (d.document.preview_exact ts i c p).mp ⟨found,hp⟩
  exact Spec.preview_timely d (Spec.release_exact v ts m _ e) live zone cur

end Parser
end DeepSeek
