import DeepSeek.Proof.Termination
import DeepSeek.Proof.Render
import DeepSeek.Proof.Complete

/-! From the template's source message to actual delivered text and JSON,
without assuming that any transition of the parser succeeds. -/
namespace DeepSeek
namespace Spec.Template

def Argument.expected (a : Argument) : Member :=
  let raw := spell a.value
  if a.string then ⟨a.key, Glimmer.JsonText.quote raw, some .string⟩
  else ⟨a.key, raw, Glimmer.JsonText.classify raw⟩

theorem Argument.member (a : Argument) (h : Glimmer.Hint) :
    a.toParameter.member h = a.expected := by
  cases b : a.string <;> simp [toParameter, b, Parameter.member, expected, Flag.encoding]

theorem Argument.exact_text (a : Argument) : a.expected.text = a.json := by
  cases b : a.string <;> simp [Member.text, expected, json, b]

theorem Argument.valid_kind (a : Argument) (h : a.Valid) : a.expected.kind.isSome = true := by
  cases b : a.string <;> simp [expected, b, h.2.2]

private theorem members (root : Json) (s : Summary) (as : List Argument)
    (nd : (s.keys ++ as.map Argument.key).Nodup) :
    ((as.map Argument.toParameter).foldl (Summary.add root) s).members =
      s.members ++ as.map Argument.expected := by
  induction as generalizing s with
  | nil => simp
  | cons a as ih =>
    have ne : a.key ∉ s.keys := by
      intro e
      exact (List.nodup_append.mp nd).2.2 a.key e a.key (by simp) rfl
    have nc : s.keys.contains a.toParameter.key = false := by simp [Argument.toParameter, ne]
    have add : (s.add root a.toParameter).members = s.members ++ [a.expected] := by
      simp only [Summary.add, nc, Bool.false_eq_true, ↓reduceIte, Argument.member]
    have next : ((s.add root a.toParameter).keys ++ as.map Argument.key).Nodup := by
      rw [Summary.add_keys, nc, ite_eq_right (by decide), List.append_assoc]
      exact nd
    rw [List.map_cons, List.foldl_cons, ih _ next, add, List.append_assoc]
    rfl

theorem Use.members_exact (u : Use) (h : u.Valid) (ts : Tools) :
    (u.toInvocation.summary ts).members = u.args.map Argument.expected := by
  let s := Summary.initial (u.toInvocation.info ts)
  exact members (u.toInvocation.root ts) s u.args h.distinct

theorem Use.observed (u : Use) (h : u.Valid) (ts : Tools) (i : Nat) :
    let c := Invocation.snapshot ts i u.toInvocation
    c.index = i ∧ c.info.qualifiedName = u.name ∧ c.arguments = u.json ∧
      c.complete = true ∧ c.preview = none := by
  have ok : (u.toInvocation.summary ts).valid = true := by
    rw [Summary.valid, u.members_exact h, List.all_eq_true]
    intro v hv
    obtain ⟨a,hm,rfl⟩ := List.mem_map.mp hv
    exact a.valid_kind (h.fields _ hm)
  have body : (u.toInvocation.summary ts).body ++ "}" = u.json := by
    simp [Summary.body, u.members_exact h, List.map_map, Function.comp_def, Argument.exact_text, json]
  have name : (u.toInvocation.info ts).qualifiedName = u.name := by
    simp only [Invocation.info, Tools.describe, toInvocation]
    split <;> rfl
  exact ⟨rfl,name,body,ok,rfl⟩

theorem published (ts : Tools) (msg : Message) (m : Mode) (r : End) (h : msg.Valid) :
    msg.Published m r ((derive ts m (wire msg m r)).result ts) := by
  have exactDoc := render_exact ts msg m r h
  simp only [Derivation.result, Derivation.status, exactDoc.1, exactDoc.2.1, exactDoc.2.2]
  constructor
  · rfl
  · rfl
  · simp [Message.document, Document.view, Document.calls, Document.finished]
  · simp [Message.document]
  · rfl
  · intro i u hi
    obtain ⟨lt,atI⟩ := List.getElem?_eq_some_iff.mp hi
    have hu : u.Valid := h _ (atI ▸ List.getElem_mem lt)
    obtain ⟨ix,name,body,ok,preview⟩ := u.observed hu ts i
    refine ⟨Invocation.snapshot ts i u.toInvocation,?_,ix,name,body,ok,preview,decide_eq_true lt⟩
    simp [Message.document, Document.view, Document.calls, Document.finished,
      List.getElem?_mapIdx, hi]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

end Spec.Template

open Spec.Template

/-- A positive round trip for any number of calls and any segmentation
of UTF-8, including EOS in the IDs or an out-of-band stop. -/
theorem Parser.template_roundtrip (v : Vocab) (ts : Tools) (m : Mode)
    (chunks : List (Array TokenId)) (end? : Option End) (msg : Message) (r : End)
    (valid : msg.Valid)
    (source : Spec.expand v (flatten chunks) ++ Spec.terminate end? = Spec.Template.wire msg m r) :
    msg.Published m r ((new v ts m).collected chunks end?) := by
  rw [collected_correct, Spec.run, source]
  exact published ts msg m r valid

theorem parse_template (v : Vocab) (ts : Tools) (m : Mode) (ids : Array TokenId)
    (msg : Message) (r : End) (valid : msg.Valid)
    (source : Spec.expand v ids.toList = (msg.render m).flatMap encode) :
    msg.Published m r (parse v ts ids m r) := by
  rw [parse_correct, Spec.run, source]
  exact published ts msg m r valid

/-- The first EOS in a complete rendered turn owns the end condition.
Later IDs, even invalid ones, and a later external stop are immaterial. -/
theorem Parser.template_eos (v : Vocab) (ts : Tools) (m : Mode)
    (chunks more : List (Array TokenId)) (e : Option End) (msg : Message)
    (valid : msg.Valid) (source : Spec.expand v (flatten chunks) = Spec.Template.wire msg m .eos) :
    msg.Published m .eos ((new v ts m).collected (chunks ++ more) e) := by
  have done := template_roundtrip v ts m chunks none msg .eos valid
    (by simpa only [Spec.terminate, List.append_nil] using source)
  rw [after_terminal _ _ _ _ done.terminal]
  exact done

theorem parse_template_eos (v : Vocab) (ts : Tools) (m : Mode) (ids more : Array TokenId)
    (msg : Message) (r : End) (valid : msg.Valid)
    (source : Spec.expand v ids.toList = (msg.render m).flatMap encode) :
    msg.Published m .eos (parse v ts (ids.push 1 ++ more) m r) := by
  have wire : Spec.expand v (Parser.flatten [ids.push 1]) = Spec.Template.wire msg m .eos := by
    simp only [Parser.flatten, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Array.toList_push, Spec.expand, List.flatMap_append, Spec.Template.wire]
    exact congrArg (· ++ [.finish .eos]) source
  have h := Parser.template_eos v ts m [ids.push 1] [more] (some r) msg valid wire
  rw [Parser.stream_eq_parse] at h
  simpa only [Parser.flatten, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Array.toList_append, Array.toArray_toList] using h

end DeepSeek
