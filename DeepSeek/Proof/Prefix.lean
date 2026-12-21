import DeepSeek.Proof.Template

namespace DeepSeek
namespace Spec.Template

theorem Message.Published.earlier {msg : Message} {m : Mode} {r : End} {x y : Result}
    (result : msg.Published m r y) (h : x.output.Stable y.output) :
    msg.PublishedPrefix m x := by
  have len : x.output.calls.size ≤ msg.calls.length := result.count ▸ h.length
  refine ⟨result.reasoning ▸ h.reasoning, result.content ▸ h.content, len, ?_⟩
  intro i c hc
  have lt := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hc).choose len
  have atI := List.getElem?_eq_getElem lt
  obtain ⟨d,hd,ix,name,body,complete,_⟩ := result.call _ _ atI
  obtain ⟨d',hd',link⟩ := h.calls i c hc
  rw [hd] at hd'
  cases hd'
  refine ⟨_,atI,link.index.trans ix,?_,body ▸ link.arguments,?_⟩
  · rw [link.info, name]
  · intro closed
    rw [link.frozen closed]
    exact ⟨body, complete⟩

/-- The unescaped format is genuinely ambiguous if the real closing
marker is permitted as arbitrary data inside a parameter. -/
theorem raw_collision :
    ∃ a b c : Argument, a.render = b.render ++ c.render ∧
      (Use.mk "x" [a]).json ≠ (Use.mk "x" [b,c]).json := by
  let b : Argument := ⟨"k",true,letters "a"⟩
  let c : Argument := ⟨"j",true,letters "b"⟩
  let a : Argument := ⟨"k",true,b.value ++ closing " parameter" ++ lf ++ opening c.label ++ c.value⟩
  refine ⟨a,b,c,?_,?_⟩
  · simp [Argument.render, a, b, c, Argument.label]
  · simp [Use.json, Argument.json, a, b, c, closing, Glimmer.JsonText.quote,
      Glimmer.JsonText.escape_append, String.intercalate_cons_cons, String.append_assoc]
    intro he
    have lt : Glimmer.JsonText.escape (Atom.char '<').text = "<" := by
      simp [Glimmer.JsonText.escape, Atom.text, String.foldl_eq_foldl_toList]
      rfl
    rw [lt] at he
    have head := congrArg (fun s : String => s.toList.head?) he
    simp only [String.toList_append] at head
    have diff : some '<' ≠ some '"' := by decide
    exact diff head

/-- No parser can recover every original argument object from DSML
without additional restrictions on unescaped values. -/
theorem no_total_inverse :
    ¬ ∃ f : Word → String, ∀ u : Use, f u.render = u.json := by
  obtain ⟨a,b,c,eq,ne⟩ := raw_collision
  rintro ⟨f,h⟩
  apply ne
  rw [← h, ← h]
  apply congrArg f
  simp [Use.render, Use.label, eq]

end Spec.Template

private theorem Spec.byte_stable (ts : Tools) (m : Mode) {xs ys : List Octet} (h : xs <+: ys) :
    ((derive ts m xs).document.view ts).Stable ((derive ts m ys).document.view ts) := by
  have obs (bs : List Octet) :
      (derive ts m bs).events.foldl Output.add {} = (derive ts m bs).document.view ts :=
    view_trace ts {} _
  rw [← obs, ← obs]
  exact Output.Stable.of_prefix {} (event_prefix ts m h)

open Spec.Template

/-- Any live observation of a canonical continuation agrees with its
source, even if the last token ends in the middle of a scalar. The premise
only compares the expanded bytes and control IDs. No assumption that the
whole continuation has this particular BPE tokenization is necessary. -/
theorem Parser.template_prefix (v : Vocab) (ts : Tools) (m : Mode)
    (chunks : List (Array TokenId)) (msg : Message) (r : End) (valid : msg.Valid)
    (source : Spec.expand v (flatten chunks) <+: Spec.Template.wire msg m r) :
    msg.PublishedPrefix m ((new v ts m).collected chunks none) := by
  rw [collected_correct, Spec.run, Spec.terminate, List.append_nil]
  exact (published ts msg m r valid).earlier (Spec.byte_stable ts m source)

end DeepSeek
