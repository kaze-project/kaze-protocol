import Glm53.Spec.Input
import Glimmer.Proof.Input

namespace Glm53
open Kaze
open Glimmer (Utf8)

@[simp] theorem pending_length (u : Utf8) : u.pending.length = u.size := by cases u <;> rfl

theorem decode_refines : Kaze.Rule.Refines decode Spec.unicode Utf8.pending := by
  intro u x
  cases x with
  | ctrl c => cases u <;> rfl
  | byte b =>
    have h := Glimmer.Utf8.refines u (.byte b)
    exact congrArg (Prod.map id (List.map asGlyph)) h

namespace Spec

theorem unicode_bytes (p bs : List UInt8) :
    Rule.trace unicode p (bs.map Octet.byte) =
    Prod.map id (List.map asGlyph)
      (Rule.trace Glimmer.Spec.utf8 p (bs.map Glimmer.Octet.byte)) := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, Rule.trace, unicode, Glimmer.Spec.utf8, ih, Prod.map, id_eq,
      List.map_append]

/-- In particular, any split into tokens giving the UTF-8 encoding of a
Lean string yields exactly its Unicode scalars, with no residual byte. -/
theorem decode_string (s : String) :
    Rule.trace unicode [] (bytes s) = ([], s.toList.map Glyph.char) := by
  rw [bytes, unicode_bytes, Glimmer.Spec.decode_string]
  simp only [Prod.map, id_eq, List.map_map]
  rfl

theorem pending_bound (xs : List Octet) :
    (Rule.trace unicode [] xs).1.length ≤ 3 := by
  have h := decode_refines.trace_eq .ready xs
  change Prod.map _ _ _ = Rule.trace unicode [] xs at h
  rw [← h]
  simp only [Prod.map, pending_length]
  cases (Rule.trace decode .ready xs).1 <;> simp [Glimmer.Utf8.size]

end Spec
end Glm53
