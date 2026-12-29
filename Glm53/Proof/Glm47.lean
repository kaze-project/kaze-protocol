import Glm53.Spec.Glm47
import Glm53.Proof.Decoded

/-! Connect the GLM-4.7 field semantics to Kaze's token parser for the
shared tool-call format. The name, key, and value are ordinary bytes.
The decoder plan and the template safety conditions are proved below. -/
namespace Glm47
open Glm53

/-- The ordinary vocabulary is a prefix of GLM-5.3's. The added tokens
start immediately after that vocabulary in each model. -/
def reindex (id : Nat) : TokenId :=
  if id < 151329 then id else id + (Vocab.count - 151329)

def turn (name key : String) (raw : Option String) : Template.Turn :=
  { calls := [⟨name, raw.toList.map fun s => ⟨Template.plain key, Template.plain s⟩⟩] }

private theorem expand_call (v : Vocab) (enc : String → List Nat)
    (name key : String) (raw : Option String)
    (payload : ∀ s ∈ name :: key :: raw.toList,
      Spec.expand v ((enc s).map reindex) = Spec.bytes s) :
    Spec.expand v ((tokens enc name key raw).map reindex) =
      Template.wire (turn name key raw).implicitRender := by
  have tag (t : Tag) (rest : Template.Text) : Template.wire (.tag t :: rest) =
      .ctrl (.tag t) :: Template.wire rest := rfl
  cases raw <;>
    simp [tokens, turn, Template.Turn.implicitRender, Template.Call.render,
      Template.Field.render, Spec.expand, List.flatMap_map, tag] at *
  · rw [payload.1]
    rfl
  · rw [payload.1, payload.2.1, payload.2.2]
    rfl

private theorem lower_string : "string".trimAscii.copy.toLower = "string" := by
  apply String.toList_inj.mp
  rw [String.toLower, String.toList_map, String.trimAscii, String.Slice.trimAscii,
    String.Slice.trimAsciiStart, String.Slice.trimAsciiEnd,
    String.Slice.dropWhile_eq_self, String.Slice.dropEndWhile_eq_self, String.copy_toSlice]
  · rfl
  · rw [String.Slice.endsWith_bool_eq_getLast?, String.copy_toSlice]
    rfl
  · rfl

def parameters (key : String) (addEmpty : Bool) : Json :=
  let fields : Array (String × Json) := #[
    ("type", .str "object"),
    ("properties", .obj #[(key, .obj #[("type", .str "string")])]),
    ("required", .arr #[.str key])]
  .obj (if addEmpty then fields.push ("allOf", .arr #[.obj #[]]) else fields)

private theorem required (key : String) (addEmpty : Bool) :
    Glimmer.Schema.required (parameters key addEmpty) = [key] := by
  cases addEmpty <;> rfl

private theorem lookup_self (k : String) (v : Json) :
    (.obj #[(k,v)] : Json).lookup k = some v := by
  simp [Glimmer.Json.lookup]

private theorem property (key : String) (addEmpty : Bool) :
    Property.get (parameters key addEmpty) key = ⟨some [.string], false⟩ := by
  have props : ((parameters key addEmpty).getObjValD "properties").lookup key =
      some (.obj #[("type", .str "string")]) := by
    cases addEmpty <;> exact lookup_self _ _
  have obj : Glimmer.Schema.resolve (parameters key addEmpty) Glimmer.Schema.depth
      (parameters key addEmpty) = parameters key addEmpty := by cases addEmpty <;> rfl
  simp only [Property.get, obj, props]
  change (Property.mk (Glimmer.Schema.types "string") false) = _
  rw [Glimmer.Schema.types, lower_string]
  rfl

private theorem safe (name key : String) (raw : Option String) (addEmpty : Bool)
    (nonempty : name ≠ "") (letters : ∀ c ∈ name.toList, Template.nameChar c) :
    (turn name key raw).Safe [⟨name, parameters key addEmpty⟩] := by
  refine ⟨by simp [turn, Template.bodySafe], by simp [turn, Template.bodySafe], ?_⟩
  intro c hc
  simp [turn] at hc
  subst c
  refine ⟨nonempty, letters, ?_⟩
  intro f hf
  simp at hf
  obtain ⟨s, _, rfl⟩ := hf
  have root : schemaOf [⟨name, parameters key addEmpty⟩] name = parameters key addEmpty := by
    simp [schemaOf, Glimmer.Tools.lookup]
  simp only [Template.Field.Safe, root, Template.plain_spelling, property]
  exact ⟨by simp [Template.fieldSafe, Template.plain, Template.allows],
         by simp [Template.fieldSafe, Template.plain, Template.allows], by rfl⟩

def object (key : String) : Argument → Json
  | .missing => .obj #[]
  | .string s => .obj #[(key, .str s)]
  | .integer n => .obj #[(key, .num (toString n))]

private def expected (name key : String) (raw : Option String) : Call :=
  { index := 0, name, registered := true, complete := true
    arguments := Spec.dictionary (raw.toList.map fun s => (key, Spec.stringValue s))
    issues := if raw.isSome then #[] else #[.missing key] }

private theorem call_eq (name key : String) (raw : Option String) (addEmpty : Bool)
    (e : Option End) :
    ((turn name key raw).expected [⟨name, parameters key addEmpty⟩] e).output.calls =
      #[expected name key raw] := by
  cases raw <;>
    simp [turn, Template.Turn.expected, Template.Call.invocation, Template.Field.argument,
      Spec.Invocation.closed, Spec.Invocation.summary, Spec.Summary.initial,
      Spec.Summary.closed, Spec.Summary.missing, Spec.Summary.add, Spec.Summary.note,
      Spec.Summary.member, registered, schemaOf, Glimmer.Tools.lookup, property, required,
      expected, Spec.dictionary, Spec.pairText, Spec.Summary.call, String.append_assoc]
  exact ⟨rfl, rfl⟩

private theorem decoded (name key s : String) :
    (expected name key (some s)).decoded? = some (object key (.string s)) := by
  let root := parameters key false
  let f : Spec.Argument := ⟨key, s⟩
  have pair := Spec.string_pair root f (by
    change (Property.get (parameters key false) key).plan = _
    rw [property]
    rfl)
  have h := Spec.object_pairs root [f]
  have render : Spec.objectText root [f] = (expected name key (some s)).arguments := by
    simp [Spec.objectText, Spec.members, f, root, property, expected,
      Spec.dictionary, Spec.pairText]
    rfl
  rw [render] at h
  simp [Spec.pairs, Spec.firstFields, pair] at h
  rw [Call.decoded?, ite_eq_left (by rfl), ← Json.parse, h]
  rfl

/-- One result for both schema spellings, across every segmentation of
the same GLM-4.7 call. Clean decoded objects coincide with the candidates. -/
theorem parse_required_string (v : Vocab) (enc : String → List Nat)
    (xs : List (Array TokenId)) (e : Option End)
    (name key : String) (raw : Option String)
    (nonempty : name ≠ "") (letters : ∀ c ∈ name.toList, Template.nameChar c)
    (payload : ∀ s ∈ name :: key :: raw.toList,
      Spec.expand v ((enc s).map reindex) = Spec.bytes s)
    (wire : Parser.flatten xs = tokens enc name key raw) :
    ∃ c : Call,
      (∀ addEmpty, ((Parser.new v [⟨name, parameters key addEmpty⟩]).collected
        (xs.map (·.map reindex)) e).output.calls = #[c]) ∧
      c.name = name ∧ c.complete = true ∧
      (raw = none → c.issues = #[.missing key]) ∧
      ∀ x, Candidate .requiredString raw x ↔ c.clean = true ∧ c.decoded? = some (object key x) := by
  refine ⟨expected name key raw, ?_, rfl, rfl, ?_, ?_⟩
  · intro addEmpty
    have flat : Parser.flatten (xs.map (·.map reindex)) = (Parser.flatten xs).map reindex := by
      simp [Parser.flatten, List.flatMap_map, List.map_flatMap]
    have expanded := expand_call v enc name key raw payload
    rw [← wire, ← flat] at expanded
    rw [Parser.template_implicit v _ _ e _ (safe name key raw addEmpty nonempty letters)
      rfl (by simp [turn]) expanded, call_eq]
  · rintro rfl
    rfl
  · intro x
    rw [required_string]
    cases raw with
    | none => simp [expected, Call.clean]
    | some s =>
      rw [decoded, show (expected name key (some s)).clean = true from rfl]
      cases x <;> simp [object, eq_comm]
end Glm47
