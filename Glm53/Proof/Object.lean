import Glm53.Spec.Arguments
import Glimmer.Proof.Object
import Glimmer.Proof.Decode

namespace Glm53.Spec

/-- A second, direct spelling of the object, by first occurrences.
No preview mode, deltas or summary records appear here. -/
def members (root : Json) (seen : List String) : List Argument → List String
  | [] => []
  | f :: more =>
    if seen.contains f.key then members root seen more
    else
      let v := value (Property.get root f.key) f.raw
      (Glimmer.JsonText.quote f.key ++ ": " ++ v.json) :: members root (seen ++ [f.key]) more

def objectText (root : Json) (args : List Argument) : String :=
  "{" ++ String.intercalate ", " (members root [] args) ++ "}"

private def extra (first : Bool) : List String → String
  | [] => ""
  | s :: ss => (if first then "" else ", ") ++ s ++ extra false ss

private theorem extra_eq (first : Bool) (xs : List String) :
    extra first xs = (if first || xs.isEmpty then "" else ", ") ++ String.intercalate ", " xs := by
  induction xs generalizing first with
  | nil => simp [extra]
  | cons x xs ih =>
    rw [extra, ih]
    cases xs <;> simp [String.intercalate_cons_cons, String.append_assoc]

private theorem body_eq (root : Json) (args : List Argument) (a : Summary) :
    (args.foldl (Summary.add root) a).body = a.body ++ extra a.keys.isEmpty (members root a.keys args) := by
  induction args generalizing a with
  | nil => simp [members, extra]
  | cons f fs ih =>
    rw [List.foldl_cons, ih]
    by_cases known : f.key ∈ a.keys
    · simp [members, known, Summary.add, Summary.duplicate]
    · have ne : (a.keys ++ [f.key]).isEmpty = false := by cases a.keys <;> rfl
      simp [members, known, Summary.add, Summary.member, extra, String.append_assoc, ne]

theorem arguments_eq (ts : Tools) (c : Invocation) (n : Nat) :
    (c.closed ts n).arguments = objectText (schemaOf ts c.name) c.fields := by
  simp [Invocation.closed, Summary.closed, objectText, Invocation.summary, body_eq, Summary.initial, extra_eq]

theorem value_valid (p : Property) (s : String) :
    Glimmer.JsonText.classify (value p s).json = some (value p s).kind := by
  have quote : Glimmer.JsonText.classify (stringValue s).json = some (stringValue s).kind := by
    simpa [Glimmer.encodeValue, Glimmer.encodeClassified, Glimmer.Hint.onlyString, stringValue] using
      Glimmer.encode_valid (some [.string]) s
  cases e : p.plan with
  | string => simpa [value,e]
  | json => cases h : Glimmer.JsonText.classify s <;> simp [value,e,h,quote]
  | infer =>
    simp only [value, e, Property.disambiguate]
    split
    · exact quote
    · exact Glimmer.encode_valid p.alternatives s

private theorem members_valid (root : Json) (seen : List String) (args : List Argument) :
    ∀ x ∈ members root seen args, Glimmer.JsonText.Cursor.Member x := by
  induction args generalizing seen with
  | nil => simp [members]
  | cons f more ih =>
    rw [members]
    split
    · exact ih _
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · let v := value (Property.get root f.key) f.raw
        exact ⟨f.key,v.json,v.kind,rfl,value_valid ..⟩
      · exact ih _ _ h

theorem object_valid (root : Json) (args : List Argument) :
    Glimmer.JsonText.classify (objectText root args) = some .object :=
  Glimmer.JsonText.Cursor.classify_object _ (members_valid root [] args)

theorem object_decodes (root : Json) (args : List Argument) :
    ∃ pairs, Json.parse (objectText root args) = .ok (.obj pairs) := by
  have h := object_valid root args
  rw [objectText, String.append_assoc] at h ⊢
  exact Glimmer.Json.parse_object _ h

/-- The type-directed selection is lossless on a string-only field. -/
theorem string_exact (p : Property) (s : String) (hs : p.plan = .string) :
    Json.parse (value p s).json = .ok (.str s) := by
  simp [value, hs, stringValue, Json.parse, Glimmer.Json.parse_quote]

end Glm53.Spec
