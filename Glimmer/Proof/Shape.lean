import Glimmer.Spec.Shape
import Kaze.Proof.Stream

namespace Glimmer.Spec
open Kaze

/-- An output word is grammatical in context. -/
def Edge (a b : Slot) (out : List Item) : Prop :=
  ∀ xs, Prefix a xs → Prefix b (xs ++ out)

namespace Edge

theorem refl (a : Slot) : Edge a a [] := fun _ h => by simpa

theorem trans {a b c : Slot} {x y : List Item} (h : Edge a b x) (k : Edge b c y) :
    Edge a c (x ++ y) := fun xs p => by rw [← List.append_assoc]; exact k _ (h xs p)

theorem say (ch : Channel) (s : String) : Edge .outside .outside (Grammar.say ch s) := by
  unfold Grammar.say
  split
  · exact refl _
  intro xs h
  cases h with
  | outside h => exact .outside (.text h)

theorem tool (name : String) : Edge .outside .outside [.tool name] := by
  intro xs h
  cases h with
  | outside h => exact .outside (.tool h)

theorem block : Edge .outside .outside [.endBlock] := by
  intro xs h
  cases h with
  | outside h => exact .outside (.block h)

theorem start (name : String) : Edge .outside .params [.invoke name] := by
  intro xs h
  cases h with
  | outside h => exact .params (ps := []) h

theorem key (k : String) : Edge .params .raw [.param k] := by
  intro xs h
  cases h with
  | params h => exact .raw (chunks := []) h

theorem data (s : String) : Edge .raw .raw (Grammar.write s) := by
  unfold Grammar.write
  split
  · exact refl _
  intro xs h
  cases h with
  | @raw ys name ps k chunks h =>
    simpa [openValue] using Prefix.raw (name := name) (ps := ps) (key := k)
      (chunks := chunks ++ [s]) h

theorem endParam (b : Bool) : Edge .raw .params [.endParam b] := by
  intro xs h
  cases h with
  | @raw ys name ps k chunks h =>
    have a := Prefix.params (name := name) (ps := ps ++ [⟨k, chunks, b⟩]) h
    unfold openCall at *
    rw [List.flatMap_append] at a
    simpa [openValue, Parameter.items] using a

theorem close : Edge .params .outside [.endInvoke] := by
  intro xs h
  cases h with
  | @params ys name ps h =>
    simpa [openCall, invocation] using Prefix.outside (Sequence.call (name := name) (ps := ps) h)

end Edge

def target : Next → Slot
  | .enter z => slot z
  | .halt info => slot info.zone

def Safe (z : Zone) (p : Next × List Item) : Prop := Edge (slot z) (target p.1) p.2

theorem jump_edge (z : Zone) {p : Next × List Item} (h : Safe z p) :
    Edge (slot z) (jump p).1.slot (jump p).2 := by
  obtain ⟨n, words⟩ := p
  cases n <;> exact h

theorem safe_fail (z : Zone) (f : Fault) (n : Nat) :
    Safe z (Grammar.failAt z f n) := Edge.refl _

theorem safe_route (z : Zone) (hz : slot z = .outside) (name : String) :
    Safe z (Grammar.go (Grammar.route name)) := by
  unfold Safe Grammar.route
  rw [hz]
  split <;> first | exact Edge.refl _ | exact Edge.tool _

theorem safe_finish (z : Zone) (s : String) (r : End) (n : Nat) :
    Safe z (Grammar.finish z s r n) := by
  cases z with
  | header o =>
    unfold Grammar.finish
    dsimp only
    split
    · exact Edge.say _ _
    split <;> exact Edge.refl _
  | body ch => exact Edge.say _ _
  | _ => exact Edge.refl _

theorem safe_control (z : Zone) (s : String) (c : Control) :
    Safe z (Grammar.control z s c) := by
  cases c with
  | finish => exact safe_finish _ _ _ _
  | invalid => exact safe_fail _ _ _
  | start =>
    cases z with
    | header => simp only [Grammar.control]; split <;> exact Edge.refl _
    | body => exact Edge.say _ _
    | _ => exact safe_fail _ _ _
  | eom => cases z <;> first | exact Edge.say _ _ | exact safe_fail _ _ _
  | message =>
    cases z with
    | header =>
      simp only [Grammar.control]
      split <;> first | exact safe_route _ rfl _ | exact safe_fail _ _ _
    | body =>
      simp only [Grammar.control]
      split <;> first | exact safe_route _ rfl _ | exact Edge.say _ _
    | _ => exact safe_fail _ _ _

theorem safe_tag (e : Expect) (s : String) {p : Zone × List Item}
    (h : Grammar.tag e s = some p) : Safe (.tag e) (Grammar.go p) := by
  cases e <;> simp [Grammar.tag, guard] at h
  all_goals
    repeat' split at h
    all_goals try simp_all
  all_goals try contradiction
  all_goals try subst p
  all_goals try (first | exact Edge.refl _ | exact Edge.block | exact Edge.close)
  all_goals try (rw [Option.bind_eq_some_iff] at h)
  all_goals
    obtain ⟨name, _, hx⟩ := h
    try simp only [Option.bind_eq_some_iff] at hx
    try obtain ⟨_, _, hx⟩ := hx
    try cases hx
    first | exact Edge.start _ | exact Edge.key _

theorem character_edge (z : Zone) (xs : Word) (c : Char) :
    Edge (slot z) (character z xs c).1.slot (character z xs c).2 := by
  cases z with
  | header => exact Edge.refl _
  | body => exact Edge.say _ _
  | tag e =>
    simp only [character]
    split
    · exact Edge.refl _
    split
    · exact jump_edge _ (safe_fail _ _ _)
    split
    · split
      · next p h => exact jump_edge _ (safe_tag e _ h)
      · exact jump_edge _ (safe_fail _ _ _)
    · exact Edge.refl _
  | value =>
    simp only [character]
    split
    · exact (Edge.data _).trans (Edge.endParam false)
    split
    · exact (Edge.data _).trans ((Edge.endParam true).trans Edge.close)
    · exact Edge.data _

theorem read_edge (s : Scan) (g : Glyph) :
    Edge s.slot (read s g).1.slot (read s g).2 := by
  cases s with
  | done => exact Edge.refl _
  | field z xs =>
    cases g with
    | char => exact character_edge _ _ _
    | ctrl => exact jump_edge _ (safe_control _ _ _)
    | badUtf8 => exact jump_edge _ (safe_fail _ _ _)
    | shortUtf8 => exact jump_edge _ (safe_finish _ _ _ _)

theorem read_edges (s : Scan) (gs : List Glyph) :
    Edge s.slot (Rule.trace read s gs).1.slot (Rule.trace read s gs).2 := by
  induction gs generalizing s with
  | nil => exact Edge.refl _
  | cons g gs ih =>
    rw [Rule.trace]
    exact (read_edge s g).trans (ih _)

theorem grammatical (gs : List Glyph) :
    Prefix (Rule.trace read start gs).1.slot (Rule.trace read start gs).2 :=
  read_edges start gs [] (.outside .nil)

end Glimmer.Spec
