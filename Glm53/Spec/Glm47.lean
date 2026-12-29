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

/-- Every integer has a distinct string preimage under the union. -/
theorem ambiguous_integer (n : Int) :
    let choices := Candidate (.anyOf .requiredString .requiredInteger) (some (toString n))
    choices (.string (toString n)) ∧ choices (.integer n) ∧
      Argument.string (toString n) ≠ .integer n := by
  simp [Candidate, Valid, render]

end Glm47
