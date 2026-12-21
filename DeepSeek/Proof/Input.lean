import DeepSeek.Spec.Input
import Glimmer.Proof.Input

namespace DeepSeek
open Kaze
open Glimmer (Utf8)
namespace Vocab
variable {A : Type}

theorem readRange_eq (v : Vocab) (k : Sink A Octet) (a : A) (i n : Nat) :
    v.readRange k a i n =
      ((List.range' i n).map fun j => Octet.byte (v.atByte j)).foldl k a := by
  induction n generalizing a i with
  | zero => rfl
  | succ n ih => rw [readRange, ih, List.range'_succ]; rfl

theorem feedId_eq (v : Vocab) (k : Sink A Octet) (a : A) (x : Nat) :
    v.feedId k a x = (Spec.piece v x).foldl k a := by
  simp only [feedId, Spec.piece]
  split
  · split
    · exact readRange_eq ..
    · rfl
  · rfl

theorem feed_eq (v : Vocab) (k : Sink A Octet) (a : A) (xs : Array TokenId) :
    xs.foldl (v.feedId k) a = (Spec.expand v xs.toList).foldl k a := by
  simp only [← Array.foldl_toList, Spec.expand, List.foldl_flatMap]
  exact congrArg (fun f => xs.toList.foldl f a) (funext fun _ => funext fun _ => feedId_eq ..)

end Vocab

theorem decode_refines : Rule.Refines decode Spec.utf8 Utf8.pending := by
  intro s x
  cases x with
  | byte b =>
    have e := Utf8.refines s (.byte b)
    exact congrArg (Prod.map id (List.map fromByte)) e
  | _ => cases s <;> rfl

namespace Spec

private theorem decode_bytes (bs p : List UInt8) :
    Rule.trace utf8 p (bs.map Octet.byte) =
    (Rule.trace Glimmer.Spec.utf8 p (bs.map Glimmer.Octet.byte)).map id (List.map fromByte) := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, Rule.trace, utf8, Glimmer.Spec.utf8, Prod.map, id_eq, ih,
      List.map_append]

/-- The scalar semantics agrees with Lean's encoder for arbitrary Unicode. -/
theorem decode_string (s : String) :
    Rule.trace utf8 [] (ordinary s) = ([], (letters s).map Glyph.atom) := by
  rw [ordinary, decode_bytes, Glimmer.Spec.decode_string]
  simp [letters, Prod.map, List.map_map, Function.comp_def, fromByte]

end Spec
end DeepSeek
