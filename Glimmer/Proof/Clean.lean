import Glimmer.Proof.Preview
import Glimmer.Proof.Blocks
import Glimmer.Proof.Decode

/-! Characterize the positive parsing signal using only the original fields
and interpretation of the tool registry, independently of issue events. -/
open Kaze

namespace Glimmer.Spec

def Parameter.accepted (root : Json) (p : Parameter) : Prop :=
  let t := Schema.property root p.key
  p.recovered = false ∧ t.unexpected = false ∧
    Hint.admits t.hint (encodeValue t.hint (String.join p.pieces)).kind = true

/-- The exact local checks, not an implementation of all of JSON Schema. -/
structure Checked (ts : Tools) (recipient name : String) (ps : List Parameter) : Prop where
  registered : (Tools.describe ts recipient name).registered = true
  aligned : (Tools.describe ts recipient name).aligned = true
  unique : (ps.map Parameter.key).Nodup
  accepted : ∀ p ∈ ps, p.accepted (schemaOf ts (Tools.describe ts recipient name).name)
  required : ∀ k ∈ Schema.required (schemaOf ts (Tools.describe ts recipient name).name),
    k ∈ ps.map Parameter.key

namespace Summary

private theorem note_clear (xs : List Issue) (b : Bool) (x : Issue) :
    note xs b x = [] ↔ xs = [] ∧ b = false := by
  cases b <;> simp [note]

private theorem add_clear (root : Json) (a : Summary) (p : Parameter) :
    (add root a p).notes = [] ↔ a.notes = [] ∧ p.key ∉ a.keys ∧ p.accepted root := by
  by_cases h : p.key ∈ a.keys
  · simp [add, duplicate, h]
  · simp only [add, List.contains_iff_mem, h, ↓reduceIte, note_clear,
      Bool.not_eq_false', Parameter.accepted]
    grind

private theorem fold_clear (root : Json) (a : Summary) (ps : List Parameter) :
    (ps.foldl (add root) a).notes = [] ↔ a.notes = [] ∧ (ps.map Parameter.key).Nodup ∧
      ∀ p ∈ ps, p.key ∉ a.keys ∧ p.accepted root := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih, add_clear]
    by_cases h : p.key ∈ a.keys
    · simp [h]
    · simp [h, add, List.nodup_cons]
      grind

private theorem required_present (root : Json) (info : CallInfo) (ps : List Parameter) :
    let a := ps.foldl (add root) (initial info)
    (Schema.required root).filter (fun k => !a.keys.contains k) = [] ↔
      ∀ k ∈ Schema.required root, k ∈ ps.map Parameter.key := by
  simp [List.filter_eq_nil_iff, keys_spec, initial]

end Summary

theorem checked_iff (ts : Tools) (i : Nat) (r name : String) (ps : List Parameter) :
    (snapshot ts i r name ps .closed).issues = #[] ↔ Checked ts r name ps := by
  rw [← Array.toList_inj]
  simp only [snapshot, Summary.view, List.toList_toArray, List.append_eq_nil_iff,
    List.map_eq_nil_iff, Summary.required_present, Summary.fold_clear]
  simp [Summary.initial, Summary.note_clear, -List.mem_map]
  constructor
  · rintro ⟨⟨⟨reg,align⟩,distinct,good⟩,req⟩
    exact ⟨reg,align,distinct,good,req⟩
  · intro h
    exact ⟨⟨⟨h.registered,h.aligned⟩,h.unique,h.accepted⟩,h.required⟩

end Glimmer.Spec

namespace Glimmer.Spec

/-- Existence of the corresponding invocation and its block confirmation,
described without inspecting the returned issues or completion flags. -/
def Qualified (ts : Tools) (xs : List Item) (i : Nat) : Prop :=
  i < confirmed xs ∧ ∃ before r name ps after,
    xs = before ++ invocation name ps ++ after ∧
    (written ts before).1 = .between i r ∧ Checked ts r name ps

private theorem fixed_slot (ts : Tools) (i : Nat) (before after : List Item) (r name : String)
    (ps : List Parameter) (hw : (written ts before).1 = .between i r) :
    ((written ts (before ++ invocation name ps ++ after)).2.foldl Output.add {}).calls[i]? =
      some (snapshot ts i r name ps .closed) := by
  have pos := snapshot_at ts before i r name ps .closed hw
  have stable := Output.Stable.of_prefix {} (Rule.trace_prefix (emit ts) writerStart
    (before ++ openCall name ps ++ Tail.closed.items) after)
  have frozen := stable.frozen pos (by rw [snapshot_complete]; rfl)
  simpa [openCall, invocation, Tail.items, written] using frozen

end Glimmer.Spec

namespace Glimmer.Parser

/-- A necessary and sufficient condition for the clean signal, including
every check performed by the parser. A schema validator may require more. -/
theorem clean_iff (v : Vocab) (ts : Tools) (chunks : List (Array TokenId)) (e : Option End)
    (i : Nat) : ((new v ts).collected chunks e).output.clean i = true ↔
      Spec.Qualified ts (Spec.items v (flatten chunks) e) i := by
  rw [Output.clean, Bool.and_eq_true, Output.blockClosed, decide_eq_true_eq,
    blocks_exact, Spec.Qualified]
  apply and_congr_right
  intro _
  constructor
  · intro good
    cases pos : ((new v ts).collected chunks e).output.calls[i]? with
    | none => simp [pos] at good
    | some c =>
      simp only [pos, Option.any_some, Bool.and_eq_true, Array.isEmpty_iff] at good
      obtain ⟨before,r,name,ps,last,after,eq,hw,_,rfl⟩ := snapshot_exact v ts chunks e pos
      rw [Spec.snapshot_complete] at good
      cases last with
      | closed =>
        exact ⟨before,r,name,ps,after, by
          simpa [Spec.openCall,Spec.invocation,Spec.Tail.items] using eq, hw,
          (Spec.checked_iff ts i r name ps).mp good.2⟩
      | _ => have := good.1; contradiction
  · rintro ⟨before,r,name,ps,after,eq,hw,ok⟩
    rw [collected_correct]
    change ((Spec.written ts (Spec.items v (flatten chunks) e)).2.foldl Output.add
      {}).calls[i]?.any _ = true
    rw [eq, Spec.fixed_slot ts i before after r name ps hw]
    simp only [Option.any_some, Bool.and_eq_true, Array.isEmpty_iff, Spec.snapshot_complete,
      Spec.Tail.complete, true_and]
    exact (Spec.checked_iff ts i r name ps).mpr ok

theorem complete_decodes (v : Vocab) (ts : Tools) (chunks : List (Array TokenId))
    (e : Option End) {i : Nat} {c : Call}
    (h : ((new v ts).collected chunks e).output.calls[i]? = some c)
    (closed : c.complete = true) :
    ∃ pairs, Json.parse c.arguments = .ok (.obj pairs) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, args⟩, valid⟩ := complete_sound v ts chunks e h closed
  rw [args, Spec.objectText, String.append_assoc] at valid ⊢
  exact Json.parse_object _ valid

end Glimmer.Parser
