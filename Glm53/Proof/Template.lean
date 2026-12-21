import Glm53.Proof.Rendering
import Glm53.Proof.Streaming

namespace Glm53
namespace Template
open Kaze

def finished (t : Turn) (e : Option End) : Spec.Document :=
  {ready t with halt := e.map (fun r => {reason := some r})}

private theorem expected_output (ts : Tools) (t : Turn) :
    t.history.output ts = (t.expected ts none).output := by
  have eq : (t.calls.map Call.invocation).mapIdx (fun i c => c.closed ts i) =
      t.calls.mapIdx (fun i c => c.invocation.closed ts i) := by
    apply List.ext_getElem?
    intro i
    simp [List.getElem?_mapIdx,Function.comp_def]
  simp [Spec.History.output,Turn.history,Turn.expected,eq]

theorem result (ts : Tools) (t : Turn) (e : Option End) (n : Nat) (h : e = none → n = 0) :
    (finished t e).result ts n = t.expected ts e := by
  have out : (finished t e).output ts = (t.expected ts e).output := by
    change _ = (t.expected ts none).output
    rw [← expected_output]
    by_cases nil : t.calls = [] <;> simp [Spec.Document.output,Spec.Document.current,finished,ready,nil]
  rw [Spec.Document.result, out]
  have cnt : t.history.calls.length = t.calls.length := by simp [Turn.history]
  simp only [finished,ready,Spec.Document.status,Mode.status,cnt]
  cases e with
  | none => rw [h rfl]; split <;> simp_all [Turn.expected,Mode.zone,Mode.current,Mode.pending]
  | some r => split <;> simp_all [Turn.expected,Mode.zone,Mode.current,Mode.pending]

private theorem finish_step (ts : Tools) (t : Turn) (r : End) :
    (Spec.read ts (ready t) (.finish r 0)).1 = finished t (some r) := by
  simp only [ready,finished]
  split <;> rfl

theorem derive_render (ts : Tools) (t : Turn) (xs : Text) (e : Option End)
    (h : scan ts {} xs = ready t) :
    let d := Spec.derive ts (wire xs ++ Spec.ending e)
    d.document = finished t e ∧ d.pending = [] := by
  simp only [Spec.derive,Rule.trace_append Spec.unicode,decode,Rule.trace_append (Spec.read ts)]
  unfold scan at h
  rw [h]
  cases e with
  | none => exact ⟨rfl,rfl⟩
  | some r => exact ⟨finish_step ts t r,rfl⟩

private theorem frozen (ts : Tools) (t : Turn) (r : End) (gs : List Glyph) :
    (Rule.trace (Spec.read ts) (finished t (some r)) gs).1 = finished t (some r) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases g <;> exact ih

theorem derive_stopped (ts : Tools) (t : Turn) (xs : Text) (r : End) (tail : List Octet)
    (h : scan ts {} xs = ready t) :
    (Spec.derive ts (wire xs ++ (.ctrl (.finish r) :: tail))).document = finished t (some r) := by
  simp only [Spec.derive,Rule.trace_append Spec.unicode,decode,Rule.trace_append (Spec.read ts)]
  unfold scan at h
  rw [h]
  change (Rule.trace (Spec.read ts) (Spec.read ts (ready t) (.finish r 0)).1 _).1 = _
  rw [finish_step,frozen]

end Template

theorem Spec.template (v : Vocab) (ts : Tools) (ids : List TokenId) (e : Option End)
    (t : Template.Turn) (payload : Template.Text)
    (h : Template.scan ts {} payload = Template.ready t)
    (wire : expand v ids = Template.wire payload) :
    meaning v ts ids e = t.expected ts e := by
  have ok := Template.derive_render ts t payload e h
  simp only [meaning,run,wire,ok.1,ok.2,List.length_nil]
  exact Template.result _ _ _ _ (fun _ => rfl)

namespace Parser

/-- The explicit </think> in a canonical continuation. Arbitrary BPE
segmentation, any number of arguments and calls, and a live or final end. -/
theorem template_roundtrip (v : Vocab) (ts : Tools) (xs : List (Array TokenId))
    (e : Option End) (t : Template.Turn) (safe : t.Safe ts)
    (wire : Spec.expand v (flatten xs) = Template.wire t.render) :
    (new v ts).collected xs e = t.expected ts e := by
  rw [collected_correct]
  exact Spec.template _ _ _ _ _ _ (Template.render_turn ts t safe) wire

/-- A tool opener in the reasoning channel can also end reasoning. -/
theorem template_implicit (v : Vocab) (ts : Tools) (xs : List (Array TokenId))
    (e : Option End) (t : Template.Turn) (safe : t.Safe ts)
    (noText : t.content = []) (calls : t.calls ≠ [])
    (wire : Spec.expand v (flatten xs) = Template.wire t.implicitRender) :
    (new v ts).collected xs e = t.expected ts e := by
  rw [collected_correct]
  exact Spec.template _ _ _ _ _ _ (Template.render_implicit ts t safe noText calls) wire

/-- A retained stop id wins even if the same block contains a tool result,
a later turn, or ill-formed bytes. -/
theorem template_terminated (v : Vocab) (ts : Tools) (xs : List (Array TokenId))
    (e : Option End) (t : Template.Turn) (safe : t.Safe ts) (r : End) (tail : List Octet)
    (wire : Spec.expand v (flatten xs) = Template.wire t.render ++ .ctrl (.finish r) :: tail) :
    (new v ts).collected xs e = t.expected ts (some r) := by
  rw [collected_correct]
  simp only [Spec.meaning,Spec.run,wire,List.append_assoc,List.cons_append]
  rw [Template.derive_stopped _ _ _ _ _ (Template.render_turn ts t safe)]
  exact Template.result _ _ _ _ (by simp)

end Parser

theorem parse_template (v : Vocab) (ts : Tools) (ids : Array TokenId)
    (e : End) (t : Template.Turn) (safe : t.Safe ts)
    (wire : Spec.expand v ids.toList = Template.wire t.render) :
    parse v ts ids e = t.expected ts (some e) := by
  rw [parse_correct]
  exact Spec.template _ _ _ _ _ _ (Template.render_turn ts t safe) wire

end Glm53
