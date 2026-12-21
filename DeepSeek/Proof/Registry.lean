import DeepSeek.Proof.Provenance

/-! The registry can affect diagnostics and missing-flag inference. It
cannot route text into a different channel or change the identity, count
or boundaries of invocations. Registration is an exact qualified match. -/
namespace DeepSeek
namespace Spec
open Kaze

private theorem emit_document (ts us : Tools) (d : Document) (x : Item) :
    (emit ts d x).1 = (emit us d x).1 := by
  obtain ⟨r,t,xs,cur,n⟩ := d
  cases x with
  | text ch => cases ch <;> rfl
  | _ => cases cur <;> rfl

private theorem trace_document (ts us : Tools) (d : Document) (xs : List Item) :
    (Rule.trace (emit ts) d xs).1 = (Rule.trace (emit us) d xs).1 := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    simp only [Rule.trace]
    rw [emit_document ts us, ih]

theorem document_independent (v : Vocab) (ts us : Tools) (m : Mode) (xs : List TokenId) (e : Option End) :
    (run v ts m xs e).document = (run v us m xs e).document :=
  trace_document ts us {} _

private theorem info_exact (ts : Tools) (inv : Invocation) :
    inv.info ts = Tools.describe ts (inv.info ts).qualifiedName := by
  simp only [Invocation.info, Tools.describe]
  split <;> simp_all

theorem Document.reported_name (d : Document) (ts : Tools) (i : Nat) (c : Call)
    (h : (d.view ts).calls[i]? = some c) :
    c.info = Tools.describe ts c.info.qualifiedName := by
  rw [get_call] at h
  split at h
  · cases hc : d.current with
    | gap => simp [live,hc] at h
    | call =>
      simp [live,hc] at h
      subst c
      exact info_exact ..
    | value =>
      simp only [live,hc,Option.some.injEq] at h
      subst c
      simp only [Summary.inValue]
      split <;> exact info_exact ..
  · obtain ⟨inv,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact info_exact ts inv

end Spec

namespace Parser

theorem registered_iff (v : Vocab) (ts : Tools) (m : Mode)
    (chunks : List (Array TokenId)) (e : Option End) (i : Nat) (c : Call)
    (h : ((new v ts m).collected chunks e).output.calls[i]? = some c) :
    c.info = Tools.describe ts c.info.qualifiedName ∧
      (c.info.registered = true ↔ c.info.validName = true ∧
       ∃ tool ∈ ts, tool.name = c.info.qualifiedName) := by
  rw [collected_correct] at h
  let d := (Spec.run v ts m (flatten chunks) e).document
  have eq := d.reported_name ts i c h
  refine ⟨eq,?_⟩
  rw [eq]
  cases hx : Tools.splitName c.info.qualifiedName <;>
    simp [Tools.describe, hx, Tools.lookup, List.find?_isSome]

theorem routing_independent (v : Vocab) (ts us : Tools) (m : Mode)
    (chunks : List (Array TokenId)) (e : Option End) :
    let x := (new v ts m).collected chunks e
    let y := (new v us m).collected chunks e
    x.status = y.status ∧ x.output.reasoning = y.output.reasoning ∧
    x.output.content = y.output.content ∧ x.output.sealedCount = y.output.sealedCount ∧
    x.output.calls.toList.map (·.info.qualifiedName) = y.output.calls.toList.map (·.info.qualifiedName) := by
  have names := (names_exact v ts m chunks e).trans (names_exact v us m chunks e).symm
  refine ⟨?_,?_,?_,?_,names⟩
  all_goals rw [collected_correct,collected_correct]
  all_goals simp only [Spec.Derivation.result, Spec.Derivation.status, Spec.Document.view,
    Spec.document_independent v ts us]
  all_goals rfl

end Parser
end DeepSeek
