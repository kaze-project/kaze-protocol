import Glm53.Spec.Template
import Glm53.Spec
import Glm53.Proof.Input
import Glm53.Proof.Viable

namespace Glm53.Template
open Kaze
open Spec (History Document Invocation)

@[simp] theorem spelling_nil : spelling [] = "" := rfl

@[simp] theorem spelling_cons (x : Atom) (xs : Text) :
    spelling (x :: xs) = x.spelling ++ spelling xs := by
  simp [spelling,String.join_cons]

@[simp] theorem plain_spelling (s : String) : spelling (plain s) = s := by
  suffices ∀ cs : List Char, spelling (cs.map Atom.char) = String.ofList cs by
    simpa [plain] using this s.toList
  intro cs
  induction cs with
  | nil => rfl
  | cons x xs ih => simp [Atom.spelling,ih,String.ofList_cons]

@[simp] theorem wire_append (xs ys : Text) : wire (xs ++ ys) = wire xs ++ wire ys := by
  simp [wire]

@[simp] theorem wire_plain (s : String) : wire (plain s) = Spec.bytes s := by
  simp only [wire,plain,List.flatMap_map,Spec.bytes, ← String.utf8Encode_toList]
  change List.flatMap _ _ = (s.toList.flatMap String.utf8EncodeChar).map Octet.byte
  induction s.toList with
  | nil => rfl
  | cons c cs ih =>
    have eq : Atom.wire (.char c) = (String.utf8EncodeChar c).map Octet.byte := by
      simp only [Atom.wire, Spec.bytes, ← String.utf8Encode_toList]
      change (((String.singleton c).toList.flatMap String.utf8EncodeChar).map Octet.byte) = _
      simp
    simp [ih,eq]

theorem decode (xs : Text) :
    Rule.trace Spec.unicode [] (wire xs) = ([],xs.map Atom.glyph) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show wire (x :: xs) = x.wire ++ wire xs by rfl,Rule.trace_append]
    have a : Rule.trace Spec.unicode [] x.wire = ([],[x.glyph]) := by
      cases x with
      | char => simp [Atom.wire,Spec.decode_string,Atom.glyph]
      | tag => rfl
    simp [a,ih]

def scan (ts : Tools) (d : Document) (xs : Text) :=
  (Rule.trace (Spec.read ts) d (xs.map Atom.glyph)).1

@[simp] theorem scan_nil (ts : Tools) (d : Document) : scan ts d [] = d := rfl

theorem scan_append (ts : Tools) (d : Document) (xs ys : Text) :
    scan ts d (xs ++ ys) = scan ts (scan ts d xs) ys := by
  simp only [scan,List.map_append,Rule.trace_append]

theorem scan_cons (ts : Tools) (d : Document) (x : Atom) (xs : Text) :
    scan ts d (x :: xs) = scan ts (Spec.read ts d x.glyph).1 xs := rfl

private theorem body_atom (ts : Tools) (h : History) (ch : Channel) (x : Atom)
    (ok : allows (fun t => t ≠ .think ∧ t ≠ .endThink ∧ t ≠ .call) x) :
    (Spec.read ts ⟨h,.body ch,none⟩ x.glyph).1 = ⟨h.append ch x.spelling,.body ch,none⟩ := by
  cases x with
  | char => rfl
  | tag t => cases t <;> first | rfl | simp [allows] at ok

theorem body_text (ts : Tools) (h : History) (ch : Channel) (xs : Text) (ok : bodySafe xs) :
    scan ts ⟨h,.body ch,none⟩ xs = ⟨h.append ch (spelling xs),.body ch,none⟩ := by
  induction xs generalizing h with
  | nil => cases ch <;> simp [History.append]
  | cons x xs ih =>
    simp only [bodySafe,List.forall_mem_cons] at ok
    rw [scan_cons,body_atom _ _ _ _ ok.1,ih _ ok.2,spelling_cons]
    cases ch <;> simp [History.append,String.append_assoc]

theorem name_text (ts : Tools) (h : History) (s : String) (xs : List Char)
    (ok : ∀ x ∈ xs, nameChar x) :
    scan ts ⟨h,.name s,none⟩ (xs.map Atom.char) = ⟨h,.name (s ++ String.ofList xs),none⟩ := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forall_mem_cons, nameChar] at ok
    rw [List.map_cons, scan_cons]
    have step : (Spec.read ts ⟨h,.name s,none⟩ (Atom.char x).glyph).1 =
        ⟨h,.name (s ++ String.singleton x),none⟩ := by
      simp [Atom.glyph,Spec.read,Spec.production,Spec.name,ok.1.1,ok.1.2,Spec.next]
    rw [step,ih _ ok.2,String.ofList_cons,String.append_assoc]

theorem key_text (ts : Tools) (h : History) (a : Invocation) (k : String)
    (xs : Text) (ok : fieldSafe .endKey xs) :
    scan ts ⟨h,.key a k,none⟩ xs = ⟨h,.key a (k ++ spelling xs),none⟩ := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    simp only [fieldSafe,List.forall_mem_cons] at ok
    have step : (Spec.read ts ⟨h,.key a k,none⟩ x.glyph).1 =
        ⟨h,.key a (k ++ x.spelling),none⟩ := by
      cases x with
      | char => rfl
      | tag t => cases t <;> first | rfl | simp [allows] at ok
    rw [scan_cons,step,ih _ ok.2,spelling_cons,String.append_assoc]

private theorem value_prefix (p : Property) (pre rest : String)
    (ok : Spec.valid p (pre ++ rest) = true) :
    (p.plan == .json && !JsonPrefix.viable (Spec.cursor pre)) = false := by
  by_cases typed : p.plan = .json
  · simp [Spec.valid,typed] at ok
    change (Glimmer.JsonText.Cursor.run {} (pre ++ rest)).finish.isSome = true at ok
    rw [Glimmer.JsonText.Cursor.run_append] at ok
    simp [Spec.cursor,JsonPrefix.viable_of_run _ _ ok]
  · simp [typed]

theorem value_text (ts : Tools) (h : History) (a : Invocation) (k s : String)
    (xs : Text) (ok : fieldSafe .endValue xs)
    (good : Spec.valid (Property.get (schemaOf ts a.name) k) (s ++ spelling xs) = true) :
    scan ts ⟨h,.value a ⟨k,s⟩,none⟩ xs =
      ⟨h,.value a ⟨k,s ++ spelling xs⟩,none⟩ := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    simp only [fieldSafe,List.forall_mem_cons] at ok
    rw [spelling_cons,← String.append_assoc] at good
    have step : (Spec.read ts ⟨h,.value a ⟨k,s⟩,none⟩ x.glyph) =
        Spec.raw ts h a ⟨k,s⟩ x.spelling := by
      cases x with
      | char => rfl
      | tag t => cases t <;> first | rfl | simp [allows] at ok
    have update : (Spec.raw ts h a ⟨k,s⟩ x.spelling).1 =
        ⟨h,.value a ⟨k,s ++ x.spelling⟩,none⟩ := by
      simp only [Spec.raw,value_prefix _ _ _ good,Bool.false_eq_true,↓reduceIte]
      split <;> rfl
    rw [scan_cons,step,update,ih _ ok.2 good,spelling_cons,String.append_assoc]

end Glm53.Template
