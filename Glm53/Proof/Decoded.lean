import Glm53.Proof.JSON.Composition
import Glm53.Proof.Values

/-! Exact decoded object exposed by Call.decoded?. The semantics parses
every selected value separately. The implementation decodes the assembled
JSON object, including all escaped keys, with the shared decoder. -/
namespace Glm53.Spec

def firstFields (seen : List String) : List Argument → List Argument
  | [] => []
  | a :: more =>
    if seen.contains a.key then firstFields seen more
    else a :: firstFields (seen ++ [a.key]) more

def entry (root : Json) (f : Argument) : JSON.Member :=
  (f.key,(value (Property.get root f.key) f.raw).json)

def pair (root : Json) (f : Argument) := JSON.readPair (entry root f)

def pairs (root : Json) (fs : List Argument) : JSON.Pairs :=
  ((firstFields [] fs).map (pair root)).toArray

theorem pair_parse (root : Json) (f : Argument) :
    (pair root f).1 = f.key ∧
    Json.parse (value (Property.get root f.key) f.raw).json = .ok (pair root f).2 :=
  ⟨rfl,JSON.parse_eq (value_valid ..)⟩

theorem string_pair (root : Json) (f : Argument) (hs : (Property.get root f.key).plan = .string) :
    pair root f = (f.key, .str f.raw) := by
  have h := pair_parse root f
  rw [string_exact _ _ hs] at h
  exact Prod.ext h.1 (Except.ok.inj h.2).symm

private theorem entries_eq (root : Json) (seen : List String) (fs : List Argument) :
    members root seen fs = ((firstFields seen fs).map (entry root)).map JSON.writePair := by
  induction fs generalizing seen with
  | nil => rfl
  | cons f fs ih =>
    simp only [members,firstFields]
    split <;> simp only [ih,List.map_cons] <;> rfl

private theorem entries_valid (root : Json) (fs : List Argument) :
    ∀ x ∈ fs.map (entry root), JSON.valid x := by
  intro x hx
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hx
  simp [JSON.valid,entry,value_valid]

theorem object_pairs (root : Json) (fs : List Argument) :
    Json.parse (objectText root fs) = .ok (.obj (pairs root fs)) := by
  rw [JSON.parse_eq (object_valid root fs), objectText,entries_eq,
    JSON.assemble _ (entries_valid _ _),List.map_map]
  rfl

private theorem rendered_valid (p : Property) (s : String) (v : Encoded)
    (h : Represents p s v) : Glimmer.JsonText.classify v.json = some v.kind := by
  rw [← value_exact p s v h,value_valid]

private def spell (x : String × Encoded) : JSON.Member := (x.1,x.2.json)

def original (x : String × Encoded) : String × Json := (x.1,JSON.read x.2.json)

private theorem original_valid (root : Json) {xs : List (String × Encoded)} {fs : List Argument}
    (h : Renders root xs fs) :
    ∀ x ∈ xs.map spell, JSON.valid x := by
  induction h with
  | nil => simp
  | cons field _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|tail
    · simp [JSON.valid,spell,rendered_valid _ _ _ field]
    · exact ih _ tail

theorem original_pairs (root : Json) {xs : List (String × Encoded)} {fs : List Argument}
    (h : Renders root xs fs) (unique : (xs.map Prod.fst).Nodup) :
    Json.parse (dictionary xs) = .ok (.obj (xs.map original).toArray) := by
  have good := object_valid root fs
  rw [typed_object _ h unique] at good
  rw [JSON.parse_eq good]
  have eq : xs.map pairText = (xs.map spell).map JSON.writePair := by rw [List.map_map]; rfl
  rw [dictionary,eq,JSON.assemble _ (original_valid _ h),List.map_map]
  rfl

end Glm53.Spec

namespace Glm53.Parser

/-- For every completed invocation, including those with diagnostics,
the actual tree contains exactly the first occurrences, in source order. -/
theorem decoded_fields (v : Vocab) (ts : Tools) (xs : List (Array TokenId)) (e : Option End)
    {i : Nat} {c : Call} (h : ((new v ts).collected xs e).output.calls[i]? = some c)
    (done : c.complete = true) :
    ∃ a, (Spec.run v ts (flatten xs) e).document.history.calls[i]? = some a ∧
      c.name = a.name ∧ c.decoded? = some (.obj (Spec.pairs (schemaOf ts a.name) a.fields)) := by
  obtain ⟨a,pos,_,name,_,args,_⟩ := complete_sound v ts xs e h done
  refine ⟨a,pos,name,?_⟩
  rw [Call.decoded?,ite_eq_left done,args,← Json.parse,Spec.object_pairs]
  rfl

theorem template_decoded (v : Vocab) (ts : Tools) (xs : List (Array TokenId))
    (e : Option End) (t : Template.Turn) (safe : t.Safe ts)
    (wire : Spec.expand v (flatten xs) = Template.wire t.render)
    (i : Nat) (c : Template.Call) (atIndex : t.calls[i]? = some c)
    (pairs : List (String × Encoded))
    (fields : Spec.Renders (schemaOf ts c.name) pairs c.invocation.fields)
    (unique : (pairs.map Prod.fst).Nodup) :
    ∃ r, ((new v ts).collected xs e).output.calls[i]? = some r ∧
      r.complete = true ∧ r.name = c.name ∧
      r.decoded? = some (.obj (pairs.map Spec.original).toArray) := by
  obtain ⟨r,whereAt,done,name,args,_⟩ :=
    template_dictionary v ts xs e t safe wire i c atIndex pairs fields unique
  refine ⟨r,whereAt,done,name,?_⟩
  rw [Call.decoded?,ite_eq_left done,args,← Json.parse,Spec.original_pairs _ fields unique]
  rfl

end Glm53.Parser
