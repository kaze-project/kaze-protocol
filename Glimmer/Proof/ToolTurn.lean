import Glimmer.Proof.Tags

/-! Round trip for the template's ordinary, single-call ATEM production. -/
namespace Glimmer.Spec
open Kaze

theorem rawObject_eq (root : Json) (ps : List Parameter) :
    rawObject root (rawFields ps) = objectText root ps := by
  suffices ∀ ks, members root ks ((rawFields ps).map (fun p => ⟨p.1, [p.2], false⟩)) =
      members root ks ps by
    unfold rawObject objectText; rw [this]
  intro ks
  induction ps generalizing ks with
  | nil => rfl
  | cons p ps ih =>
    simp only [rawFields, List.map_cons, members] at *
    split <;> simp [-List.map_map, ih, Parameter.memberText, String.join_cons, String.join_nil]

private theorem fields_exact (fields : Fields) (h : ValidFields fields) :
    ∃ ps, rawFields ps = fields ∧
    Rule.trace read (.field (.tag .parameter) []) (textWord (fieldsText fields)) =
      (.field (.tag .parameter) [], ps.flatMap Parameter.items) := by
  induction fields with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons kv rest ih =>
    obtain ⟨k,v⟩ := kv
    have h1 := h (k,v) (.head _)
    obtain ⟨ps, raw, hps⟩ := ih (fun _ he => h _ (.tail _ he))
    obtain ⟨parts, d, ha⟩ := value_exact _ h1
    refine ⟨⟨k,parts,false⟩ :: ps, ?_, ?_⟩
    · change (k, String.join parts) :: rawFields ps = _
      simp only [ha, String.ofList_toList, raw]
    have dv : Rule.trace read (.field .value []) (textWord (v ++ "</atem:parameter>")) =
        (.field (.tag .parameter) [], parts.map Item.data ++ [.endParam false]) := by
      rw [textWord, String.toList_append]
      exact d
    rw [fieldsText, textWord_append, Rule.trace_append, param_tag _]
    simp only [textWord_append (v ++ "</atem:parameter>"), Rule.trace_append, dv]
    rw [textWord_append "\n"]
    have nl : textWord "\n" = [.char '\n'] := rfl
    simp only [nl, List.cons_append, List.nil_append, skip_lf, hps, List.flatMap_cons,
      Parameter.items, List.append_assoc]

private theorem block_open :
    Rule.trace read (.field (.tag .block) []) (textWord "<atem:function_calls>") =
      (.field (.tag .firstInvoke) [], []) :=
  tag_exact .block "<atem:function_calls" _ _ rfl (by decide) rfl

private theorem call_close :
    Rule.trace read (.field (.tag .parameter) []) (textWord "</atem:invoke>") =
      (.field (.tag .nextInvoke) [], [.endInvoke]) :=
  tag_exact .parameter "</atem:invoke" _ _ rfl (by decide) rfl

private theorem block_close :
    Rule.trace read (.field (.tag .nextInvoke) []) (textWord "</atem:function_calls>") =
      (.field (.body .trailing) [], [.endBlock]) :=
  tag_exact .nextInvoke "</atem:function_calls" _ _ rfl (by decide) rfl

theorem block_exact (name : String) (fields : Fields) (h : Routable name)
    (safe : ValidFields fields) :
    ∃ ps, rawFields ps = fields ∧
    Rule.trace read (.field (.tag .block) []) (textWord (blockText name fields)) =
      (.field (.body .trailing) [], invocation name ps ++ [.endBlock]) := by
  obtain ⟨ps, raw, hp⟩ := fields_exact fields safe
  refine ⟨ps, raw, ?_⟩
  have nl : textWord "\n" = [.char '\n'] := rfl
  have openInv := invoke_tag name h.2.1
  unfold blockText
  rw [textWord_append, Rule.trace_append, block_open]
  simp only [textWord_append "\n", nl, List.cons_append, List.nil_append, skip_lf]
  rw [textWord_append, Rule.trace_append, openInv]
  simp only [textWord_append "\n", nl, List.cons_append, List.nil_append, skip_lf]
  rw [textWord_append, Rule.trace_append, hp]
  dsimp only
  rw [textWord_append, Rule.trace_append, call_close]
  simp only [textWord_append "\n", nl, List.cons_append, List.nil_append, skip_lf, block_close,
    invocation, List.append_assoc]

theorem items_turn (name : String) (fields : Fields) (h : Routable name)
    (safe : ValidFields fields) (r : End) :
    ∃ ps, rawFields ps = fields ∧
    (Rule.trace read start (spelled (" to=" ++ name) (blockText name fields) r)).2 =
      [.tool name] ++ invocation name ps ++ [.endBlock] := by
  obtain ⟨ps, raw, hp⟩ := block_exact name fields h safe
  refine ⟨ps, raw, ?_⟩
  have route : Grammar.route name = (.tag .block, [.tool name]) := by
    obtain ⟨_,ne,a,b,c,d⟩ := h
    unfold Grammar.route
    split <;> first | contradiction | rfl
  rw [read_turn _ name _ _ (simple_recipient _ h.1 h.2.1)]
  simp only [route, Rule.trace_append]
  unfold textWord at hp
  rw [hp]
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rfl


private theorem single_invoke (ts : Tools) (n : String) (ps : List Parameter) :
    let xs := [.tool n] ++ invocation n ps ++ [.endBlock]
    let o := (written ts xs).2.foldl Output.add {}
    let info := Tools.describe ts n n
    o.calls.size = 1 ∧ o.blockClosed 0 = true ∧
      ∃ c, o.calls[0]? = some c ∧ c.complete = true ∧
        c.info = info ∧ c.arguments = objectText (schemaOf ts info.name) ps := by
  let xs := [.tool n] ++ invocation n ps ++ [.endBlock]
  let mid := (Rule.trace (emit ts) (.between 0 n) (invocation n ps)).2
  let info := Tools.describe ts n n
  have m := invocation_exact ts 0 n n ps
  have e : written ts xs = (.between 1 n, mid ++ [Event.seal 1]) := by
    unfold written xs writerStart
    rw [List.append_assoc, List.singleton_append, Rule.trace]
    simp only [emit, Rule.trace_append, m.1, List.nil_append, Rule.trace,
      List.append_nil, mid]
  have ledger := trace_calls ts writerStart xs [] {} CallsMatch.initial
  simp only [List.nil_append] at ledger
  change CallsMatch (written ts xs).2 ((written ts xs).2.foldl Output.add {})
    (written ts xs).1.closed (written ts xs).1.active at ledger
  rw [e] at ledger
  let o := (mid ++ [Event.seal 1]).foldl Output.add {}
  have size : o.calls.size = 1 := ledger.size
  have nz : 0 < o.calls.size := by omega
  let c := o.calls[0]
  have pos : o.calls[0]? = some c := by simp [c,nz]
  have closed : o.blockClosed 0 = true := by
    simp [o, Output.blockClosed, Output.add]
    omega
  have hn : c.info = info := by
    have eq : o.calls[0]?.map Call.info = (mid ++ [Event.seal 1]).findSome? (Event.declares 0) :=
      ledger.first 0
    have hm : mid.head? = some (.start 0 info) := m.2.1
    obtain ⟨rest, he⟩ := List.head?_eq_some_iff.mp hm
    simpa [pos, he, Event.declares, List.findSome?_cons] using eq
  have ha : c.arguments = objectText (schemaOf ts info.name) ps := by
    have eq : (o.calls[0]?.map Call.arguments).getD "" = Event.fragments 0 (mid ++ [Event.seal 1]) :=
      ledger.fragments 0
    have he : Event.fragments 0 mid = objectText (schemaOf ts info.name) ps := m.2.2
    simpa [pos, Event.fragments_append, he, Event.argumentAt, Event.index?] using eq
  dsimp only [xs] at e
  simp only [e]
  exact ⟨size, closed, c, pos, (ledger.index 0 c pos).2.mpr (by change 0 < 1; decide), hn, ha⟩

/-- The ATEM block produced by the template round trips. The type-directed
choice for ambiguous scalar spellings is explicit in `rawObject`. -/
theorem tool_turn (ts : Tools) (n : String) (fs : Fields) (h : Routable n)
    (safe : ValidFields fs) (r : End) :
    let o := (derive ts (turn (" to=" ++ n) (blockText n fs) r)).result.output
    let info := Tools.describe ts n n
    o.calls.size = 1 ∧ o.blockClosed 0 = true ∧
      ∃ c, o.calls[0]? = some c ∧ c.complete = true ∧
        c.info = info ∧ c.arguments = rawObject (schemaOf ts info.name) fs := by
  obtain ⟨ps, hp, hi⟩ := items_turn n fs h safe r
  simp only [derive, Derivation.result, decode_turn, hi]
  rw [← hp, rawObject_eq]
  exact single_invoke ts n ps

end Glimmer.Spec

namespace Glimmer.Parser

theorem tool_turn (v : Vocab) (ts : Tools) (chunks : List (Array TokenId))
    (end? : Option End) (n : String) (fs : Spec.Fields) (r : End)
    (name : Spec.Routable n) (values : Spec.ValidFields fs)
    (h : Spec.expand v (flatten chunks) ++ Spec.terminate end? =
      Spec.turn (" to=" ++ n) (Spec.blockText n fs) r) :
    let o := ((new v ts).collected chunks end?).output
    let info := Tools.describe ts n n
    o.calls.size = 1 ∧ o.blockClosed 0 = true ∧
      ∃ c, o.calls[0]? = some c ∧ c.complete = true ∧
        c.info = info ∧ c.arguments = Spec.rawObject (Spec.schemaOf ts info.name) fs := by
  rw [collected_correct, Spec.run, h]
  exact Spec.tool_turn ts n fs name values r

end Glimmer.Parser
