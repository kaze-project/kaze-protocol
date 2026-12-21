import Glm53.Proof.Source

/-! A structural delimiter must be backed by an actual token id. Ordinary
BPE bytes, even an exact copy of all the XML-like syntax, cannot forge one. -/
namespace Glm53.Spec.Source
open Kaze

def markId : Tag → Option TokenId
  | .think => some 154841 | .endThink => some 154842
  | .call => some 154843 | .endCall => some 154844
  | .key => some 154847 | .endKey => some 154848
  | .value => some 154849 | .endValue => some 154850
  | .literal _ => none

def tagId : Glyph → Option TokenId
  | .tag t => markId t
  | _ => none

private def wireId : Octet → Option TokenId
  | .ctrl (.tag t) => markId t
  | _ => none

private theorem no_marks (xs : List Glimmer.Glyph) :
    (xs.map asGlyph).filterMap tagId = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> exact ih

private theorem byte_tags (p : List UInt8) (x : Octet) :
    ((unicode p x).2.filterMap tagId).Sublist ([x].filterMap wireId) := by
  cases x with
  | byte b =>
    rw [unicode]
    simp only [no_marks]; exact List.nil_sublist _
  | ctrl c =>
    cases c with
    | tag t =>
      cases p with
      | nil => exact List.Sublist.refl _
      | cons => exact List.nil_sublist _
    | _ => exact List.Sublist.refl _

private theorem wire_tags (p : List UInt8) (xs : List Octet) :
    ((Rule.trace unicode p xs).2.filterMap tagId).Sublist (xs.filterMap wireId) := by
  induction xs generalizing p with
  | nil => exact .refl _
  | cons x xs ih =>
    have h := (byte_tags p x).append (ih (unicode p x).1)
    rw [← List.filterMap_append, ← List.filterMap_append] at h
    exact h

private theorem bytes_empty (xs : List UInt8) :
    (xs.map Octet.byte).filterMap wireId = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem piece_tags (v : Vocab) (i : TokenId) :
    ((piece v i).filterMap wireId).Sublist [i] := by
  simp only [piece]
  split
  · split
    · simpa only [bytes_empty] using List.nil_sublist [i]
    · exact List.nil_sublist _
  · unfold control
    split
    all_goals first | exact List.nil_sublist _ | exact List.Sublist.refl _

/-- This also holds in the middle of a UTF-8 character. The single ID
can contribute at most its own structural marker, and no other. -/
theorem piece_markers (u : Glimmer.Utf8) (v : Vocab) (i : TokenId) :
    ((Rule.trace decode u (piece v i)).2.filterMap tagId).Sublist [i] := by
  have eq := decode_refines.trace_eq u (piece v i)
  change Prod.map _ _ _ = Rule.trace unicode u.pending (piece v i) at eq
  have h := (wire_tags u.pending (piece v i)).trans (piece_tags v i)
  rw [← eq] at h
  exact h

private theorem expansion (v : Vocab) (ids : List TokenId) :
    ((expand v ids).filterMap wireId).Sublist ids := by
  induction ids with
  | nil => exact .refl _
  | cons x xs ih =>
    have h := (piece_tags v x).append ih
    rw [← List.filterMap_append] at h
    exact h

theorem markers (v : Vocab) (ids : List TokenId) (e : Option End) :
    ((glyphs v ids e).filterMap tagId).Sublist ids := by
  apply (wire_tags [] (expand v ids ++ ending e)).trans
  rw [List.filterMap_append]
  have none : (ending e).filterMap wireId = [] := by cases e <;> rfl
  rw [none,List.append_nil]
  exact expansion v ids

def argIds (_ : Argument) : List TokenId := [154847,154848,154849,154850]

def frame (a : Invocation) : List TokenId := [154843] ++ a.fields.flatMap argIds ++ [154844]

private theorem fields {a xs} (h : Open a xs) :
    ([154843] ++ a.fields.flatMap argIds).Sublist (xs.filterMap tagId) := by
  induction h with
  | named nm _ =>
    obtain ⟨_,rfl⟩ := nm.starts
    exact (List.nil_sublist _).cons_cons _
  | space _ _ ih => rw [List.filterMap_append]; exact ih.trans (List.sublist_append_left ..)
  | @argument c xs k sep v key raw _ _ _ _ ih =>
    have step {p q : List TokenId} (h : p.Sublist q) (n : TokenId) (ys : Word) :
        (p ++ [n]).Sublist (q ++ [n] ++ ys.filterMap tagId) :=
      (h.append_right [n]).trans (List.sublist_append_left ..)
    have done := (step (step (step ih 154847 k) 154848 sep) 154849 v).append_right [154850]
    simpa [argIds,field,header,keyPart,List.append_assoc,List.filterMap_append,tagId,markId] using done

theorem Prior.frames {h xs} (p : Prior h xs) :
    (h.calls.flatMap frame).Sublist (xs.filterMap tagId) := by
  induction p with
  | first b => simp [b.no_calls]
  | space _ _ _ ih => rw [List.filterMap_append]; exact ih.trans (List.sublist_append_left ..)
  | call _ op ih =>
    have s := (ih.append (fields op)).append_right [154844]
    simpa [History.close,frame,List.append_assoc,List.filterMap_append,tagId,markId] using s

theorem Located.frames {h m xs} (w : Located h m xs) :
    (h.calls.flatMap frame).Sublist (xs.filterMap tagId) := by
  cases w with
  | body b => exact (Prior.first b).frames
  | after pr _ => exact pr.frames
  | name pr _ | args pr _ | key pr _ _ | before pr _ _ _ | value pr _ _ _ _ =>
    rw [List.filterMap_append]
    exact pr.frames.trans (List.sublist_append_left ..)

end Glm53.Spec.Source

theorem Glm53.Parser.control_ids (v : Vocab) (ts : Tools) (xs : List (Array TokenId))
    (e : Option End) :
    ((Spec.run v ts (flatten xs) e).document.history.calls.flatMap Spec.Source.frame).Sublist
      (flatten xs) := by
  obtain ⟨used,tail,eq,_,w⟩ := source_grammar v ts xs e
  apply List.Sublist.trans _ (Spec.Source.markers v _ e)
  rw [eq,List.filterMap_append]
  exact w.frames.trans (List.sublist_append_left ..)
