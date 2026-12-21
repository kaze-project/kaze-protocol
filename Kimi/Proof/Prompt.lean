import Kimi.Spec.Prompt

namespace Kimi

namespace Spec

theorem Spells.append {v : Vocab} {xs ys : List TokenId} {a b : ByteArray}
    (hx : Spells v xs a) (hy : Spells v ys b) : Spells v (xs ++ ys) (a ++ b) := by
  induction hx with
  | nil => simpa using hy
  | cons hi _ ih => rw [List.cons_append, ByteArray.append_assoc]; exact .cons hi ih

theorem Spells.wire {v : Vocab} {xs : List TokenId} {a : ByteArray} (h : Spells v xs a) :
    expand v xs = a.data.toList.map Octet.byte := by
  induction h with
  | nil => rfl
  | cons hi _ ih =>
    simp only [expand, List.flatMap_cons, piece, hi, ByteArray.data_append, Array.toList_append,
      List.map_append] at *
    rw [ih]

end Spec

namespace Mode
open Spec

private theorem channel_iff (m : Mode) (bs : ByteArray) :
    channel? bs = some m ↔ (m = .thinking ∧ bs = "think".toByteArray) ∨
      (m = .response ∧ bs = "response".toByteArray) := by
  have ne : "think".toByteArray ≠ "response".toByteArray := by decide
  simp only [channel?, beq_iff_eq]
  split <;> grind

private theorem probe_spelling {v : Vocab} {xs : List TokenId} {bs : ByteArray}
    (h : Spells v xs bs) (rest : List TokenId) (acc : ByteArray) :
    probe v (xs.reverse ++ rest) acc = probe v rest (bs ++ acc) := by
  induction h generalizing rest with
  | nil => simp
  | @cons i e ys b hi _ ih =>
    have hn : i ≠ 163587 := by intro eq; subst i; contradiction
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, ih,
      ByteArray.append_assoc]
    simp [probe, hn, hi]

private theorem probe_sound {v : Vocab} {xs : List TokenId} {m : Mode} {acc : ByteArray}
    (h : probe v xs acc = some m) :
    ∃ history name bs, xs.reverse = history ++ (163587 :: name) ∧
      Spells v name bs ∧ channel? (bs ++ acc) = some m := by
  induction xs generalizing acc with
  | nil => contradiction
  | cons i xs ih =>
    rw [probe] at h
    split at h
    · next he =>
      subst_vars
      exact ⟨xs.reverse, [], ByteArray.empty, by simp [beq_iff_eq.mp he], .nil, by simpa⟩
    · cases hi : v.entry? i with
      | none => simp [hi] at h
      | some e =>
        simp only [hi, Option.bind_eq_bind, Option.bind] at h
        obtain ⟨history, name, bs, eq, hs, he⟩ := ih h
        have single : Spells v [i] e.bytes := by
          simpa using Spells.cons hi Spells.nil
        exact ⟨history, name ++ [i], bs ++ e.bytes, by simp [eq], hs.append single,
          by rw [ByteArray.append_assoc]; exact he⟩

private theorem last_ten (ids : Array TokenId) :
    (ids.extract (ids.size - 10) ids.size).toList = ids.toList.drop (ids.size - 10) := by
  rw [Array.toList_extract, List.extract_eq_take_drop, List.take_of_length_le]
  simp

/-- Soundness and completeness of prompt detection, with arbitrary
earlier messages and arbitrary subdivisions of the final channel name. -/
theorem ofPrompt_iff (v : Vocab) (ids : Array TokenId) (m : Mode) :
    ofPrompt? v ids = some m ↔ Prefill v ids.toList m := by
  rw [ofPrompt?, last_ten]
  constructor
  · intro h
    split at h
    · next xs eq =>
      obtain ⟨history, name, bs, parts, hs, he⟩ := probe_sound h
      have tail : ids.toList.drop (ids.size - 10) =
          history ++ (163587 :: name ++ [163589]) := by
        simpa [parts] using congrArg List.reverse eq
      have len := congrArg List.length tail
      simp only [List.length_drop, Array.length_toList, List.length_append, List.length_cons,
        List.length_nil] at len
      rw [ByteArray.append_empty] at he
      refine ⟨ids.toList.take (ids.size - 10) ++ history, name, bs, ?_,
        by omega, hs, (channel_iff m bs).mp he⟩
      rw [List.append_assoc, ← tail, List.take_append_drop]
    · contradiction
  · rintro ⟨history, name, bs, h, len, hs, hm⟩
    have hl := congrArg List.length h
    simp only [Array.length_toList, List.length_append, List.length_cons, List.length_nil] at hl
    have hi : ids.size - 10 ≤ history.length := by omega
    rw [h, List.drop_append_of_le_length hi]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.append_assoc,
      List.nil_append, List.cons_append, probe_spelling hs, ByteArray.append_empty]
    rw [probe, ite_eq_left (beq_self_eq_true _)]
    exact (channel_iff m bs).mpr hm

end Mode
end Kimi
