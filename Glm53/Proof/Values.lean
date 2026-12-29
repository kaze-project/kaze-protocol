import Glm53.Proof.Template
import Glm53.Proof.Fragments

/-! The template omits quotes for an outer string. This file separates
the collisions that no deterministic parser can resolve from the fields
on which exact typed recovery is possible. -/
namespace Glm53.Spec
open Glimmer (Hint)
open Glimmer.JsonText (classify quote)

/-- A typed value whose rendering can be read without a type collision.
For strings, the raw spelling may not also be an admitted non-string.
For non-strings the template uses JSON, with no outer padding. When the
numeric alternative is restricted to integers, zero renders as "0". -/
inductive Represents (p : Property) (s : String) : Encoded → Prop where
  | string (allowed : Hint.admits p.hint .string = true)
      (distinct : ∀ k, classify s = some k → k ≠ .string → Hint.admits p.hint k = false) :
      Represents p s ⟨.string,quote s⟩
  | json (k : Kind) (allowed : Hint.admits p.hint k = true) (other : k ≠ .string)
      (kind : classify s = some k) (tight : s.trimAscii.copy = s)
      (zero : k = .integer → Hint.admits p.hint .string = true →
        Hint.admits p.hint .number = false → s ≠ "-0") :
      Represents p s ⟨k,s⟩

private theorem only (p : Property) (h : p.plan = .string) {k : Kind}
    (admitKind : Hint.admits p.hint k = true) : k = .string := by
  simp only [Property.plan] at h
  split at h
  · next only =>
    cases z : p.hint with
    | none => simp [z,Hint.onlyString] at only
    | some ks =>
      simp [z,Hint.onlyString] at only
      simp [z,Hint.admits] at admitKind
      exact only.2 k admitKind
  · split at h <;> contradiction

private theorem json_excludes (p : Property) (h : p.plan = .json) :
    Hint.admits p.hint .string = false := by
  simp only [Property.plan] at h
  split at h
  · contradiction
  · split at h
    · next ok =>
      cases z : p.hint <;> simp [z,Hint.hasString] at ok
      simp [Hint.admits,ok]
    · contradiction

private theorem alternatives (p : Property) (k : Kind) :
    Hint.admits p.alternatives k = Hint.admits p.hint k := by
  cases e : p.hint with
  | none => simp only [Property.alternatives,e]; cases k <;> rfl
  | some ks => simp [Property.alternatives,e]

theorem infer_value (p : Property) (s : String) (h : p.plan = .infer) :
    value p s =
      match classify s with
      | none => stringValue s
      | some k => if k == .string || !Hint.admits p.hint k then stringValue s
                  else p.disambiguate s ⟨k,s.trimAscii.copy⟩ := by
  have facts : Hint.onlyString p.alternatives = false ∧ Hint.hasString p.alternatives = true := by
    cases e : p.hint with
    | none => simp only [Property.alternatives,e]; exact ⟨rfl,rfl⟩
    | some ks =>
      simp [Property.plan,e] at h
      simp [Property.alternatives,e]
      split at h <;> try contradiction
      split at h <;> simp_all
  simp only [value,h,Glimmer.encodeValue,Glimmer.encodeClassified,
    ← Glimmer.JsonText.Cursor.classify_trim,facts.1,Bool.false_eq_true,↓reduceIte]
  cases eq : classify s <;>
    simp [Glimmer.Hint.keepsRaw, facts.2, alternatives, stringValue]
  · rfl
  split <;> rfl

theorem value_exact (p : Property) (s : String) (v : Encoded) (rep : Represents p s v) :
    value p s = v := by
  cases rep with
  | string allowed distinct =>
    cases hp : p.plan with
    | string => simp [value,hp,stringValue]
    | json => rw [json_excludes p hp] at allowed; contradiction
    | infer =>
      rw [infer_value p s hp]
      cases e : classify s with
      | none => rfl
      | some k =>
        by_cases eq : k = .string
        · simp [eq,stringValue]
        · simp [distinct k e eq,stringValue]
  | json k allowed other kind tight zero =>
    cases hp : p.plan with
    | string => exact False.elim (other (only p hp allowed))
    | json => simp [value,hp,kind]
    | infer =>
      have str := string_admitted p (by simp [hp])
      simp [Property.mismatch] at str
      simp [infer_value p s hp,kind,other,allowed,tight,Property.disambiguate,Property.mismatch]
      grind


/-- Ordered, typed source dictionary and its raw rendering. -/
inductive Renders (root : Json) : List (String × Encoded) → List Argument → Prop where
  | nil : Renders root [] []
  | cons {key : String} {v : Encoded} {s : String} {more args}
      (field : Represents (Property.get root key) s v) (rest : Renders root more args) :
      Renders root ((key,v) :: more) (⟨key,s⟩ :: args)

def pairText (p : String × Encoded) := quote p.1 ++ ": " ++ p.2.json

def dictionary (pairs : List (String × Encoded)) :=
  "{" ++ String.intercalate ", " (pairs.map pairText) ++ "}"

private theorem typed_members (root : Json) (seen : List String) {ps : List (String × Encoded)}
    {args : List Argument} (h : Renders root ps args) (unique : (ps.map Prod.fst).Nodup)
    (fresh : ∀ p ∈ ps, p.1 ∉ seen) :
    members root seen args = ps.map pairText := by
  induction h generalizing seen with
  | nil => rfl
  | @cons k v s rest args field _ ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    have newKey : k ∉ seen := fresh (k,v) (by simp)
    simp [members,newKey,pairText,value_exact _ _ _ field]
    exact ih _ unique.2 (by
      intro a ha
      simp [fresh _ (.tail _ ha)]
      exact fun eq => unique.1 (List.mem_map.mpr ⟨a,ha,eq⟩))

theorem typed_object (root : Json) {ps : List (String × Encoded)} {args : List Argument}
    (h : Renders root ps args) (unique : (ps.map Prod.fst).Nodup) :
    objectText root args = dictionary ps := by
  rw [objectText,typed_members _ _ h unique (by simp),dictionary]

end Glm53.Spec

namespace Glm53.Parser

/-- Exact recovery of the original typed dictionary on a collision-free
template turn, including the service's actual coalesced feeds. -/
theorem template_dictionary (v : Vocab) (ts : Tools) (xs : List (Array TokenId))
    (e : Option End) (t : Template.Turn) (safe : t.Safe ts)
    (wire : Spec.expand v (flatten xs) = Template.wire t.render)
    (i : Nat) (c : Template.Call) (atIndex : t.calls[i]? = some c)
    (pairs : List (String × Encoded))
    (fields : Spec.Renders (schemaOf ts c.name) pairs c.invocation.fields)
    (unique : (pairs.map Prod.fst).Nodup) :
    ∃ r, ((new v ts).collected xs e).output.calls[i]? = some r ∧
      r.complete = true ∧ r.name = c.name ∧ r.arguments = Spec.dictionary pairs ∧
      ((new v ts).deliver xs e).2.foldl (Event.appendArguments i) "" = Spec.dictionary pairs := by
  rw [fragments_exact,template_roundtrip v ts xs e t safe wire]
  have eq : (t.expected ts e).output.calls[i]? = some (c.invocation.closed ts i) := by
    simp [Template.Turn.expected,List.getElem?_mapIdx,atIndex]
  have obj : (c.invocation.closed ts i).arguments = Spec.dictionary pairs := by
    rw [Spec.arguments_eq]
    exact Spec.typed_object _ fields unique
  refine ⟨_,eq,rfl,rfl,obj,?_⟩
  simp [Output.argumentsAt,eq,obj]

end Glm53.Parser
