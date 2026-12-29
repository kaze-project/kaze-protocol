import Glm53.Proof.Integer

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

/-- Concrete JSON encodings of the union, including either declaration order. -/
inductive UnionForm where
  | types (integerFirst : Bool)
  | anyOf (integerFirst : Bool)

private def ordered (first : Bool) (a b : Json) :=
  if first then #[b, a] else #[a, b]

def field : Option UnionForm → Json
  | none => .obj #[("type", .str "string")]
  | some (.types b) => .obj #[("type", .arr (ordered b (.str "string") (.str "integer")))]
  | some (.anyOf b) =>
    let types := ordered b (.obj #[("type", .str "string")]) (.obj #[("type", .str "integer")])
    .obj #[("anyOf", .arr types)]

def parameters (key : String) (addEmpty : Bool) (form : Option UnionForm := none) : Json :=
  let fields : Array (String × Json) := #[
    ("type", .str "object"), ("properties", .obj #[(key, field form)]),
    ("required", .arr #[.str key])]
  .obj (if addEmpty then fields.push ("allOf", .arr #[.obj #[]]) else fields)

private def prop : Option UnionForm → Property
  | none => ⟨some [.string], false⟩
  | some (.types true) | some (.anyOf true) => ⟨some [.integer, .string], false⟩
  | some (.types false) | some (.anyOf false) => ⟨some [.string, .integer], false⟩

private theorem type_names :
    Glimmer.Schema.types "string" = some [.string] ∧
    Glimmer.Schema.types "integer" = some [.integer] := by
  have lower (s : String) (h : s = "string" ∨ s = "integer") :
      s.trimAscii.copy.toLower = s := by
    apply String.toList_inj.mp
    rw [String.toLower, String.toList_map, String.trimAscii, String.Slice.trimAscii,
      String.Slice.trimAsciiStart, String.Slice.trimAsciiEnd, String.Slice.dropWhile_eq_self,
      String.Slice.dropEndWhile_eq_self, String.copy_toSlice]
    · rcases h with rfl|rfl <;> rfl
    · rw [String.Slice.endsWith_bool_eq_getLast?, String.copy_toSlice]
      rcases h with rfl|rfl <;> rfl
    · rcases h with rfl|rfl <;> rfl
  constructor
  · rw [Glimmer.Schema.types, lower _ (.inl rfl)]
    rfl
  · rw [Glimmer.Schema.types, lower _ (.inr rfl)]
    rfl

private theorem inferred (root : Json) (form : Option UnionForm) :
    Glimmer.Schema.inferTypes root (field form) = (prop form).hint := by
  have pair (a b : String) (ha : Glimmer.Schema.types a = some [.string])
      (hb : Glimmer.Schema.types b = some [.integer]) :
      (Glimmer.Hint.union (Glimmer.Hint.union (some []) (Glimmer.Schema.types a))
         (Glimmer.Schema.types b) = some [.string, .integer]) ∧
      (Glimmer.Hint.union (Glimmer.Hint.union (some []) (Glimmer.Schema.types b))
         (Glimmer.Schema.types a) = some [.integer, .string]) := by
    rw [ha, hb]
    exact ⟨rfl,rfl⟩
  have eq := pair _ _ type_names.1 type_names.2
  cases form with
  | none => exact type_names.1
  | some u =>
    cases u with
    | types b | anyOf b =>
      cases b
      · exact eq.1
      · exact eq.2

private theorem required (key : String) (empty : Bool) (form : Option UnionForm) :
    Glimmer.Schema.required (parameters key empty form) = [key] := by
  cases empty <;> rfl

private theorem property (key : String) (empty : Bool) (form : Option UnionForm) :
    Property.get (parameters key empty form) key = prop form := by
  have one : (.obj #[(key, field form)] : Json).lookup key = some (field form) := by
    simp [Glimmer.Json.lookup]
  let root := parameters key empty form
  have props : (root.getObjValD "properties").lookup key = some (field form) := by
    unfold root
    cases empty <;> exact one
  have obj : Glimmer.Schema.resolve root Glimmer.Schema.depth root = root := by
    unfold root
    cases empty <;> rfl
  change Property.get root key = _
  simp only [Property.get, obj, props, inferred]
  cases form with
  | none => rfl
  | some u => cases u <;> rename_i b <;> cases b <;> rfl

private theorem union_value (u : UnionForm) (s : String) :
    Spec.value (prop (some u)) s =
      if ambiguous (some s) then ⟨.integer, s⟩ else Spec.stringValue s := by
  have plan : (prop (some u)).plan = .infer := by
    cases u <;> rename_i b <;> cases b <;> rfl
  rw [Spec.infer_value _ _ plan]
  cases h : Glimmer.JsonText.classify s with
  | none => simp [ambiguous, h]
  | some k =>
    cases u <;> rename_i b <;> cases b <;> cases k <;>
      simp [ambiguous, h, prop, Property.disambiguate, Glimmer.Hint.admits,
        Property.mismatch, Spec.stringValue]
    all_goals grind

private def selected (union : Bool) (s : String) : Encoded :=
  if union && ambiguous (some s) then ⟨.integer, s⟩ else Spec.stringValue s

private theorem value (form : Option UnionForm) (s : String) :
    Spec.value (prop form) s = selected form.isSome s := by
  cases form with
  | none => rfl
  | some u => simpa [selected] using union_value u s

private theorem admitted (form : Option UnionForm) (s : String) :
    (prop form).mismatch (selected form.isSome s).kind = false := by
  cases form with
  | none => rfl
  | some u =>
    cases u <;> rename_i b <;> cases b <;> unfold selected <;> split <;> rfl

private theorem safe (name key : String) (raw : Option String) (empty : Bool)
    (form : Option UnionForm)
    (nonempty : name ≠ "") (letters : ∀ c ∈ name.toList, Template.nameChar c) :
    (turn name key raw).Safe [⟨name, parameters key empty form⟩] := by
  refine ⟨by simp [turn, Template.bodySafe], by simp [turn, Template.bodySafe], ?_⟩
  intro c hc
  simp [turn] at hc
  subst c
  refine ⟨nonempty, letters, ?_⟩
  intro f hf
  simp at hf
  obtain ⟨s, _, rfl⟩ := hf
  simp only [Template.Field.Safe, Template.plain_spelling]
  refine ⟨by simp [Template.fieldSafe, Template.plain, Template.allows],
          by simp [Template.fieldSafe, Template.plain, Template.allows], ?_⟩
  simp [schemaOf, Glimmer.Tools.lookup, property]
  cases form with
  | none => rfl
  | some u => cases u <;> rename_i b <;> cases b <;> rfl

def object (key : String) : Argument → Json
  | .missing => .obj #[]
  | .string s => .obj #[(key, .str s)]
  | .integer n => .obj #[(key, .num (toString n))]

private def expected (name key : String) (raw : Option String) (union : Bool) : Call :=
  { index := 0, name, registered := true, complete := true
    arguments := Spec.dictionary (raw.toList.map fun s => (key, selected union s))
    issues := if raw.isSome then #[] else #[.missing key] }

private theorem call_eq (name key : String) (raw : Option String) (empty : Bool)
    (form : Option UnionForm) (e : Option End) :
    ((turn name key raw).expected [⟨name, parameters key empty form⟩] e).output.calls =
      #[expected name key raw form.isSome] := by
  cases raw <;>
    simp [turn, Template.Turn.expected, Template.Call.invocation, Template.Field.argument,
      Spec.Invocation.closed, Spec.Invocation.summary, Spec.Summary.initial,
      Spec.Summary.closed, Spec.Summary.missing, Spec.Summary.add, Spec.Summary.note,
      Spec.Summary.member, registered, schemaOf, Glimmer.Tools.lookup, property, required,
      expected, Spec.dictionary, Spec.pairText, Spec.Summary.call, String.append_assoc,
      value, admitted]
  cases form with
  | none => rfl
  | some u => cases u <;> rename_i b <;> cases b <;> rfl

private theorem decoded (name key s : String) (form : Option UnionForm) :
    (expected name key (some s) form.isSome).decoded? =
      some (.obj #[(key, JSON.read (selected form.isSome s).json)]) := by
  let f : Spec.Argument := ⟨key, s⟩
  have h := Spec.object_pairs (parameters key false form) [f]
  simp [Spec.objectText, Spec.members, f, property, value, Spec.pairs, Spec.firstFields,
    Spec.pair, Spec.entry, JSON.readPair] at h
  rw [Call.decoded?, ite_eq_left (by rfl), ← Json.parse]
  simp [expected, Spec.dictionary, Spec.pairText, h]
  rfl

private theorem read_text (s : String) :
    JSON.read (Spec.stringValue s).json = .str s := by
  have h := Spec.value_valid ⟨some [.string], false⟩ s
  change Glimmer.JsonText.classify (Glimmer.JsonText.quote s) = some .string at h
  have eq := JSON.parse_eq h
  rw [Json.parse, Glimmer.Json.parse_quote] at eq
  exact (Except.ok.inj eq).symm

private theorem collected (v : Vocab) (enc : String → List Nat)
    (xs : List (Array TokenId)) (e : Option End)
    (name key : String) (raw : Option String)
    (nonempty : name ≠ "") (letters : ∀ c ∈ name.toList, Template.nameChar c)
    (payload : ∀ s ∈ name :: key :: raw.toList,
      Spec.expand v ((enc s).map reindex) = Spec.bytes s)
    (wire : Parser.flatten xs = tokens enc name key raw) (empty : Bool) (form : Option UnionForm) :
    ((Parser.new v [⟨name, parameters key empty form⟩]).collected
      (xs.map (·.map reindex)) e).output.calls = #[expected name key raw form.isSome] := by
  have flat : Parser.flatten (xs.map (·.map reindex)) = (Parser.flatten xs).map reindex := by
    simp [Parser.flatten, List.flatMap_map, List.map_flatMap]
  have expanded := expand_call v enc name key raw payload
  rw [← wire, ← flat] at expanded
  rw [Parser.template_implicit v _ _ e _ (safe name key raw empty form nonempty letters)
    rfl (by simp [turn]) expanded, call_eq]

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
  refine ⟨expected name key raw false, ?_, rfl, rfl, ?_, ?_⟩
  · exact fun b => collected v enc xs e name key raw nonempty letters payload wire b none
  · rintro rfl
    rfl
  · intro x
    rw [required_string]
    cases raw with
    | none => simp [expected, Call.clean]
    | some s =>
      have read := decoded name key s none
      simp [selected, read_text] at read
      rw [read, show (expected name key (some s) false).clean = true from rfl]
      cases x <;> simp [object, eq_comm]

/-- Every spelling and chunking produces the same complete call. Missing
input is diagnosed. The decoded result is precisely the preferred source,
including when the raw string is the only possible source. -/
theorem parse_union (v : Vocab) (enc : String → List Nat)
    (xs : List (Array TokenId)) (e : Option End)
    (name key : String) (raw : Option String)
    (nonempty : name ≠ "") (letters : ∀ c ∈ name.toList, Template.nameChar c)
    (payload : ∀ s ∈ name :: key :: raw.toList,
      Spec.expand v ((enc s).map reindex) = Spec.bytes s)
    (wire : Parser.flatten xs = tokens enc name key raw) :
    ∃ c : Call,
      (∀ form empty, ((Parser.new v [⟨name, parameters key empty (some form)⟩]).collected
        (xs.map (·.map reindex)) e).output.calls = #[c]) ∧
      c.name = name ∧ c.complete = true ∧
      (raw = none → c.issues = #[.missing key]) ∧
      ∀ x, Preferred raw x ↔ c.clean = true ∧ c.decoded? = some (object key x) := by
  refine ⟨expected name key raw true, ?_, rfl, rfl, ?_, ?_⟩
  · exact fun u b => collected v enc xs e name key raw nonempty letters payload wire b (some u)
  · rintro rfl
    rfl
  · intro x
    cases raw with
    | none => simp [Preferred, union_candidates, expected, Call.clean]
    | some s =>
      have read := decoded name key s (some (.types false))
      simp only [Option.isSome_some, selected, Bool.true_and] at read
      rw [read, show (expected name key (some s) true).clean = true from rfl]
      split
      · next yes =>
        obtain ⟨n, h⟩ := (ambiguous_iff _).mp ((ambiguity_correct _).mp yes)
        obtain rfl := Option.some.inj h
        rw [preferred_integer, (read_integer n).2]
        cases x <;> simp [object, -Int.toString_eq_repr]
        exact ⟨fun eq => congrArg toString eq.symm, fun eq => (integer_injective eq).symm⟩
      · next no =>
        rw [preferred_string s (fun ⟨n, h⟩ => no ((ambiguity_correct _).mpr
          ((ambiguous_iff _).mpr ⟨n, congrArg some h⟩))), read_text]
        cases x <;> simp [object, eq_comm]

end Glm47
