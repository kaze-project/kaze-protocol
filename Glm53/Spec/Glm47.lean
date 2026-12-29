/-!
The GLM-4.7 tool format writes an outer string verbatim and an integer in
decimal. Fix the tool name and one key. Absence means the key/value pair
was omitted, which is distinct from an empty value. No parser or schema
inference is imported here.
-/
namespace Glm47

inductive Argument where
  | missing
  | string (s : String)
  | integer (n : Int)

def render : Argument → Option String
  | .missing => none
  | .string s => some s
  | .integer n => some (toString n)

/-- One call after the generation prompt. Only the payload uses BPE.
The six delimiters are the IDs in zai-org/GLM-4.7 at 602d01e. -/
def tokens (encode : String → List Nat) (name key : String) (raw : Option String) : List Nat :=
  [151352] ++ encode name ++
    (raw.toList.flatMap fun s => [151356] ++ encode key ++ [151357, 151358] ++ encode s ++ [151359]) ++
    [151353]

/-- Object constraints for the fixed key, restricted to these source values. -/
inductive Schema where
  | any
  | requiredString
  | requiredInteger
  | allOf (a b : Schema)
  | anyOf (a b : Schema)

def Valid : Schema → Argument → Prop
  | .any, _ => True
  | .requiredString, x => ∃ s, x = .string s
  | .requiredInteger, x => ∃ n, x = .integer n
  | .allOf a b, x => Valid a x ∧ Valid b x
  | .anyOf a b, x => Valid a x ∨ Valid b x

def Equivalent (a b : Schema) : Prop := ∀ x, Valid a x ↔ Valid b x

def Candidate (s : Schema) (wire : Option String) (x : Argument) : Prop :=
  Valid s x ∧ render x = wire

theorem allOf_empty (s : Schema) : Equivalent (.allOf s .any) s := by
  intro x
  simp [Valid]

theorem candidates_congruent {a b : Schema} (h : Equivalent a b) (wire : Option String) :
    Candidate a wire = Candidate b wire := by
  funext x
  exact propext (and_congr (h x) Iff.rfl)

theorem required_string (wire : Option String) (x : Argument) :
    Candidate .requiredString wire x ↔ ∃ s, wire = some s ∧ x = .string s := by
  cases x <;> simp [Candidate, Valid, render, eq_comm]

def stringOrInteger := Schema.anyOf .requiredString .requiredInteger

/-- Every integer has a distinct string preimage under the union. -/
theorem ambiguous_integer (n : Int) :
    let choices := Candidate stringOrInteger (some (toString n))
    choices (.string (toString n)) ∧ choices (.integer n) ∧
      Argument.string (toString n) ≠ .integer n := by
  simp [Candidate, stringOrInteger, Valid, render]

def Ambiguous (s : Schema) (wire : Option String) : Prop :=
  ∃ x y, Candidate s wire x ∧ Candidate s wire y ∧ x ≠ y

/-- Policy is separate from validity. Only an actual integer candidate
can displace the string candidate. -/
def Preferred (wire : Option String) (x : Argument) : Prop :=
  Candidate stringOrInteger wire x ∧
    ∀ n, Candidate stringOrInteger wire (.integer n) → x = .integer n

theorem union_candidates (wire : Option String) (x : Argument) :
    Candidate stringOrInteger wire x ↔
      (∃ s, wire = some s ∧ x = .string s) ∨
      (∃ n : Int, wire = some (toString n) ∧ x = .integer n) := by
  cases x <;> simp [Candidate, stringOrInteger, Valid, render, eq_comm]

theorem ambiguous_iff (wire : Option String) :
    Ambiguous stringOrInteger wire ↔ ∃ n : Int, wire = some (toString n) := by
  constructor
  · rintro ⟨x, y, hx, hy, ne⟩
    rcases (union_candidates ..).mp hx with ⟨s, rfl, rfl⟩ | ⟨n, h, _⟩
    · rcases (union_candidates ..).mp hy with ⟨t, h, rfl⟩ | ⟨n, h, _⟩
      · exact False.elim (ne (congrArg _ (Option.some.inj h)))
      · exact ⟨n, h⟩
    · exact ⟨n, h⟩
  · rintro ⟨n, rfl⟩
    exact ⟨_, _, ambiguous_integer n⟩

private theorem unsigned (m n : Nat) (eq : m.repr = n.repr) : m = n := by
  simpa [Nat.repr_eq_ofList_toDigits] using congrArg (fun s : String =>
    Nat.ofDigitChars 10 s.toList 0) eq

private theorem sign (m n : Nat) : m.repr ≠ "-" ++ n.repr := by
  intro eq
  have h := congrArg String.toList eq
  rw [Nat.repr_eq_ofList_toDigits, String.toList_ofList, String.toList_append] at h
  have mem : '-' ∈ Nat.toDigits 10 m := by rw [h]; exact .head _
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) mem
  contradiction

theorem integer_injective {m n : Int} (h : toString m = toString n) : m = n := by
  cases m <;> cases n <;> simp [Int.repr] at h ⊢
  · exact congrArg Int.ofNat (unsigned _ _ h)
  · exact sign _ _ h
  · exact sign _ _ h.symm
  · exact Nat.succ.inj (unsigned _ _ h)

theorem preferred_integer (n : Int) (x : Argument) :
    Preferred (some (toString n)) x ↔ x = .integer n := by
  constructor
  · intro h
    exact h.2 n (ambiguous_integer n).2.1
  · rintro rfl
    refine ⟨(ambiguous_integer n).2.1, ?_⟩
    intro m h
    exact congrArg Argument.integer (integer_injective (Option.some.inj h.2).symm)

theorem preferred_string (s : String) (unique : ¬ ∃ n : Int, s = toString n) (x : Argument) :
    Preferred (some s) x ↔ x = .string s := by
  have noInt (n : Int) : s ≠ toString n := fun h => unique ⟨n, h⟩
  simp [Preferred, union_candidates, noInt, -Int.toString_eq_repr]

theorem preferred_unique_iff (wire : Option String) :
    (∃ x, ∀ y, Preferred wire y ↔ y = x) ↔ wire.isSome = true := by
  cases wire with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
    rintro ⟨x, h⟩
    have preferred := (h x).mpr rfl
    simp [Preferred, union_candidates] at preferred
  | some s =>
    refine iff_of_true ?_ rfl
    by_cases h : ∃ n : Int, s = toString n
    · obtain ⟨n, rfl⟩ := h
      exact ⟨_, preferred_integer n⟩
    · exact ⟨_, preferred_string s h⟩

theorem no_negative_zero (n : Int) : toString n ≠ "-0" := by
  cases n with
  | ofNat m => exact sign m 0
  | negSucc m =>
    intro h
    change "-" ++ (m+1).repr = "-" ++ (0 : Nat).repr at h
    have eq := unsigned (m+1) 0 (by simpa using h)
    contradiction

end Glm47
