import Kaze.Proof.Stream
import Glimmer.Spec.Input
import Glimmer.Utf8

namespace Glimmer
open Kaze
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

namespace Utf8

def pending : Utf8 → List UInt8
  | .ready => []
  | .one a => [a]
  | .two a b => [a,b]
  | .three a b c => [a,b,c]

theorem second_iff (a b : UInt8) :
    second a b = true ↔ Spec.lower a.toNat ≤ b.toNat ∧ b.toNat ≤ Spec.upper a.toNat := by
  simp [second, cont, between, Spec.lower, Spec.upper, UInt8.le_iff_toNat_le,
    UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj]
  repeat' split
  all_goals omega

@[simp] theorem map_scalar (n : Nat) : Prod.map pending id (scalar n) = Spec.decoded n := rfl

private theorem acc3 (a b c : UInt8) :
    acc (acc (a.toNat - 224) b) c =
    4096 * (a.toNat - 224) + 64 * (b.toNat - 128) + (c.toNat - 128) := by
  unfold acc
  omega

private theorem acc4 (a b c d : UInt8) :
    acc (acc (acc (a.toNat - 240) b) c) d =
    262144 * (a.toNat - 240) + 4096 * (b.toNat - 128) +
        64 * (c.toNat - 128) + (d.toNat - 128) := by
  unfold acc
  omega


theorem refines : Rule.Refines step Spec.utf8 pending := by
  intro s x
  cases x with
  | ctrl c => cases s <;> cases c <;> rfl
  | byte b =>
    cases s <;> simp only [step, pending, Spec.utf8,
      List.cons_append, List.nil_append, Spec.scalar, ingest, second_iff, cont, between,
      Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt,
      UInt8.reduceToNat]
    all_goals
      repeat' split
    all_goals try rw [map_scalar]
    all_goals first | rw [acc4] | rw [acc3] | rfl

end Utf8

namespace Spec

private theorem lead (a : UInt8) (ha : 194 ≤ a.toNat ∧ a.toNat ≤ 244) :
    utf8 [] (.byte a) = ([a], []) := by
  simp [utf8, scalar, ha, show ¬a.toNat < 128 by omega]

private theorem second (a b : UInt8) (ha : 224 ≤ a.toNat)
    (hb : lower a.toNat ≤ b.toNat ∧ b.toNat ≤ upper a.toNat) :
    utf8 [a] (.byte b) = ([a,b], []) := by
  simp [utf8, scalar, hb, Nat.not_lt.mpr ha]

private theorem third (a b c : UInt8) (ha : 240 ≤ a.toNat)
    (hc : 128 ≤ c.toNat ∧ c.toNat ≤ 191) :
    utf8 [a,b] (.byte c) = ([a,b,c], []) := by
  simp [utf8, scalar, hc, Nat.not_lt.mpr ha]

private theorem decode1 (a : UInt8) (ha : a.toNat < 128) :
    Rule.trace utf8 [] [.byte a] = decoded a.toNat := by
  simp [Rule.trace, utf8, scalar, ha, decoded]

private theorem decode2 (a b : UInt8) (ha : 194 ≤ a.toNat ∧ a.toNat < 224)
    (hb : lower a.toNat ≤ b.toNat ∧ b.toNat ≤ upper a.toNat) :
    Rule.trace utf8 [] [.byte a, .byte b] =
      decoded (64 * (a.toNat - 192) + (b.toNat - 128)) := by
  rw [Rule.trace, lead a (by omega)]
  simp [Rule.trace, utf8, scalar, ha, hb, decoded]

private theorem decode3 (a b c : UInt8) (ha : 224 ≤ a.toNat ∧ a.toNat < 240)
    (hb : lower a.toNat ≤ b.toNat ∧ b.toNat ≤ upper a.toNat)
    (hc : 128 ≤ c.toNat ∧ c.toNat ≤ 191) :
    Rule.trace utf8 [] [.byte a, .byte b, .byte c] =
      decoded (4096 * (a.toNat - 224) + 64 * (b.toNat - 128) + (c.toNat - 128)) := by
  rw [Rule.trace, lead a (by omega)]
  simp only [Rule.trace, second a b ha.1 hb]
  simp [utf8, scalar, ha, hc, decoded]

private theorem decode4 (a b c d : UInt8) (ha : 240 ≤ a.toNat ∧ a.toNat ≤ 244)
    (hb : lower a.toNat ≤ b.toNat ∧ b.toNat ≤ upper a.toNat)
    (hc : 128 ≤ c.toNat ∧ c.toNat ≤ 191)
    (hd : 128 ≤ d.toNat ∧ d.toNat ≤ 191) :
    Rule.trace utf8 [] [.byte a, .byte b, .byte c, .byte d] =
      decoded (262144 * (a.toNat - 240) + 4096 * (b.toNat - 128) +
        64 * (c.toNat - 128) + (d.toNat - 128)) := by
  rw [Rule.trace, lead a (by omega)]
  simp only [Rule.trace, second a b (by omega) hb, third a b c ha.1 hc]
  simp [utf8, scalar, hd, decoded]

private theorem decoded_char (n : Nat) (c : Char) (h : n = c.toNat) :
    decoded n = ([], [.char c]) := by simp [decoded, h]

set_option maxHeartbeats 1500000 in
theorem decode_char (c : Char) :
    Rule.trace utf8 [] ((String.utf8EncodeChar c).map Octet.byte) = ([], [.char c]) := by
  have hv := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar, Char.toNat_val] at hv
  simp only [String.utf8EncodeChar, Char.toNat_val]
  repeat' split
  all_goals simp only [List.map_cons, List.map_nil]
  · rw [decode1]
    · apply decoded_char
      simp only [UInt8.toNat_ofNat']; omega
    · simp only [UInt8.toNat_ofNat']; omega
  · rw [decode2]
    · apply decoded_char
      simp only [UInt8.toNat_ofNat']; omega
    · simp only [UInt8.toNat_ofNat']; omega
    · simp only [UInt8.toNat_ofNat', lower, upper]
      repeat' split
      all_goals omega
  · rw [decode3]
    · apply decoded_char
      simp only [UInt8.toNat_ofNat']; omega
    · simp only [UInt8.toNat_ofNat']; omega
    · simp only [UInt8.toNat_ofNat', lower, upper]
      repeat' split
      all_goals omega
    · simp only [UInt8.toNat_ofNat']; omega
  · rw [decode4]
    · apply decoded_char
      simp only [UInt8.toNat_ofNat']; omega
    · simp only [UInt8.toNat_ofNat']; omega
    · simp only [UInt8.toNat_ofNat', lower, upper]
      repeat' split
      all_goals omega
    · simp only [UInt8.toNat_ofNat']; omega
    · simp only [UInt8.toNat_ofNat']; omega

/-- Agreement with Lean's own UTF-8 encoder, independent of token segmentation. -/
theorem decode_string (s : String) :
    Rule.trace utf8 [] (s.toByteArray.data.toList.map Octet.byte) =
      ([], s.toList.map Glyph.char) := by
  rw [← String.utf8Encode_toList]
  change Rule.trace utf8 [] ((s.toList.flatMap String.utf8EncodeChar).map Octet.byte) = _
  induction s.toList with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, List.map_append, Rule.trace_append, decode_char]
    simp [ih]

end Spec
end Glimmer
