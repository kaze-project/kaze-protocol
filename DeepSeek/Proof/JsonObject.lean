import DeepSeek.Proof.Embedded
import DeepSeek.Proof.Access
import DeepSeek.Proof.Preview
import DeepSeek.Proof.Template

/-!
The whole assembled JSON object decodes to the chosen fields **in order**.
This is stronger than recognition of its outer type. An arbitrarily nested
JSON member is interpreted as if decoded alone, and no key can be added
by what began as part of a value.
-/
namespace DeepSeek
open Glimmer.Json.Internal Glimmer.JsonText

namespace Embedded.State

private def keyText (b : Builder) (s : String) : State :=
  ⟨⟨.str true .normal,[.obj],.object⟩,{ b with text := s }⟩

private theorem short (b : Builder) (s : String) (c : Char)
    (ok : inString true .slash c = .str true .normal) (ne : c ≠ 'u') :
    step ((keyText b s).step '\\') c = keyText b (s.push (Builder.unescape c)) := by
  change step ⟨⟨.str true .slash,[.obj],.object⟩,{b with text := s}⟩ c = _
  simp [step,Cursor.step,ok,keyText,Builder.step,Builder.char,ne,Builder.push]

private theorem control (b : Builder) (s : String) (n : Nat) (h : n < 32) :
    (keyText b s).read (("\\u00".push (n/16).digitChar).push (n%16).digitChar) =
      keyText b (s.push (Char.ofNat n)) := by
  simp only [read,String.toList_push,List.foldl_append]
  let mid : State := ⟨⟨.str true (.hex 1 0 false),[.obj],.object⟩,{ b with text := s }⟩
  change step (mid.step (n/16).digitChar) (n%16).digitChar = _
  have hi := Cursor.hex_digit (n/16) (by omega)
  have lo := Cursor.hex_digit (n%16) (by omega)
  have eq : 16 * (n/16) + n%16 = n := by omega
  simp [step,mid,Cursor.step,inString,hi,lo,Builder.step,Builder.char,Builder.push,keyText,
    eq,show n < 55296 by omega]

private theorem key_char (b : Builder) (s : String) (c : Char) :
    (keyText b s).read (escChar "" c) = keyText b (s.push c) := by
  unfold escChar
  split
  · exact short b s '"' rfl (by decide)
  · exact short b s '\\' rfl (by decide)
  · exact short b s 'n' rfl (by decide)
  · exact short b s 'r' rfl (by decide)
  · exact short b s 't' rfl (by decide)
  · exact short b s 'b' rfl (by decide)
  · exact short b s 'f' rfl (by decide)
  split
  · next h => simpa using control b s c.toNat h
  · simp_all [read,keyText,step,Cursor.step,inString,Builder.step,Builder.char,Builder.push]

private theorem key_body (b : Builder) (s : String) (cs : List Char) :
    (keyText b s).read (escape (String.ofList cs)) = keyText b (s ++ String.ofList cs) := by
  induction cs generalizing s with
  | nil => simp [read]
  | cons c cs ih =>
    have first : escape (String.singleton c) = escChar "" c := by
      simp [escape, String.foldl_eq_foldl_toList]
    rw [String.ofList_cons,escape_append,first,read_append,key_char,ih,
      ← String.append_assoc,String.append_singleton]

private theorem read_key (s : State) (first : Bool) (ps : Fields)
    (ok : s.AtKey first ps) (key : String) :
    let t := s.read (quote key ++ ": ")
    t.scan = Cursor.wrap {} ∧ t.tree.stack = [.object ps key] ∧ t.tree.text = "" := by
  obtain ⟨scan,⟨fs,v,u,i,k⟩⟩ := s
  obtain ⟨eq,rfl,rfl⟩ := ok
  cases eq
  let b : Builder := ⟨[.object ps ""],v,"",i,k⟩
  have start : read ⟨Cursor.keyAt first,b⟩ "\"" = keyText b "" := by cases first <;> rfl
  have body := key_body b "" key.toList
  simp only [String.ofList_toList,String.empty_append] at body
  unfold Cursor.keyAt b at start
  rw [quote,read_append,read_append,read_append,start,body]
  exact ⟨rfl,rfl,rfl⟩

end Embedded.State

namespace Spec
open Embedded

def Member.decoded (m : Member) : String × Json :=
  (m.key,(Glimmer.Json.parse m.value).toOption.getD .null)

theorem Summary.decodes (s : Summary) (h : s.Sound) (ok : s.valid = true) :
    ∀ m ∈ s.members, Glimmer.Json.parse m.value = .ok m.decoded.2 := by
  intro m hm
  have good : (classify m.value).isSome = true := by
    rw [h.classified m hm]
    exact List.all_eq_true.mp ok m hm
  obtain ⟨j,eq⟩ := (Glimmer.Json.parse_iff _).mpr good
  rw [Member.decoded,eq]
  rfl

private theorem read_member (s : Embedded.State) (first : Bool) (ps : Fields) (atK : s.AtKey first ps)
    (m : Member) (good : Glimmer.Json.parse m.value = .ok m.decoded.2) :
    let t := s.read m.text
    (t.read ", ").AtKey false (ps.push m.decoded) ∧
      (t.read "}").Finished (ps.push m.decoded) := by
  let u := s.read (quote m.key ++ ": ")
  obtain ⟨eq,start,blank⟩ := s.read_key first ps atK m.key
  have self : u = ⟨Cursor.wrap {},u.tree⟩ := by rw [← eq]
  unfold u at self
  rw [Member.text,State.read_append,self]
  exact State.read_value ⟨ps,m.key⟩ u.tree start blank _ _ good

private theorem read_members (s : Embedded.State) (first : Bool) (ps : Fields) (atK : s.AtKey first ps)
    (m : Member) (ms : List Member)
    (good : ∀ x ∈ m::ms, Glimmer.Json.parse x.value = .ok x.decoded.2) :
    (s.read (String.intercalate ", " ((m::ms).map Member.text) ++ "}")).Finished
      (ps ++ ((m::ms).map Member.decoded).toArray) := by
  induction ms generalizing s first ps m with
  | nil =>
    have h := (read_member _ _ _ atK m (good m (by simp))).2
    simp only [List.map_cons,List.map_nil,String.intercalate_singleton,State.read_append]
    simpa using h
  | cons u us ih =>
    have h := (read_member _ _ _ atK m (good m (by simp))).1
    have h' := ih _ false _ h u (fun y hy => good y (.tail m hy))
    rw [List.map_cons,List.map_cons,String.intercalate_cons_cons,String.append_assoc,
      State.read_append,State.read_append,State.read_append,← State.read_append]
    rw [Array.push_eq_append,Array.append_assoc] at h'
    rw [List.map_cons,List.toArray_cons]
    exact h'

/-- The actual parser of the assembled string returns exactly these
members, with their original keys and independently parsed values. -/
theorem Summary.object_exact (s : Summary) (sound : s.Sound) (ok : s.valid = true) :
    Glimmer.Json.parse (s.body ++ "}") =
      .ok (Glimmer.Json.mkObj (s.members.map Member.decoded)) := by
  have valid := s.decodes sound ok
  let text := s.body ++ "}"
  let fields := (s.members.map Member.decoded).toArray
  have done : (State.read {} text).Finished fields := by
    unfold text fields body
    rw [String.append_assoc,State.read_append]
    cases e : s.members with
    | nil => simp only [List.map_nil,String.intercalate_nil,String.empty_append]; exact ⟨rfl,rfl⟩
    | cons m ms =>
      rw [e] at valid
      have h : (State.read {} "{").AtKey true #[] := ⟨rfl,rfl,rfl⟩
      simpa using read_members _ _ _ h m ms valid
  have hv : (State.read {} text).scan.finish.isSome = true := by rw [done.1]; rfl
  rw [State.parse_read _ hv]
  change Except.ok (State.read {} text).value = Except.ok (Glimmer.Json.obj fields)
  rw [State.value,done.1,done.2]
  rfl

def Parameter.asMember (root : Json) (p : Parameter) : Member :=
  p.member (Glimmer.Schema.property root p.key).hint

private def Summary.selected (s : Summary) (key : String) : Option Member :=
  s.members.reverse.find? (fun m => m.key == key)

private theorem Summary.selected_none (s : Summary) (k : String) :
    s.selected k = none ↔ k ∉ s.keys := by
  simp [selected,keys,List.find?_eq_none]

private theorem Summary.selected_add (s : Summary) (r : Json) (p : Parameter) (k : String) :
    (s.add r p).selected k =
      (s.selected k <|> if p.key = k then some (p.asMember r) else none) := by
  by_cases eq : p.key = k
  · subst k
    by_cases has : p.key ∈ s.keys
    · have h : s.selected p.key ≠ none := by simpa [selected_none]
      rcases Option.ne_none_iff_exists'.mp h with ⟨m, hm⟩
      have keep : (s.add r p).selected p.key = s.selected p.key := by
        simp [selected,add,has]
      rw [keep,hm]; rfl
    have missing := (s.selected_none p.key).mpr has
    rw [missing]
    simp [add,has,selected,Parameter.asMember]
  · simp only [eq,↓reduceIte]
    simp [selected,add]
    split <;> simp [eq]

private theorem Invocation.selected (inv : Invocation) (ts : Tools) (k : String) :
    (inv.summary ts).selected k = (inv.firstValue k).map (Parameter.asMember (inv.root ts)) := by
  have go (ps : List Parameter) (s : Summary) :
      (ps.foldl (Summary.add (inv.root ts)) s).selected k =
        (s.selected k <|> (ps.find? (fun p => p.key == k)).map (Parameter.asMember (inv.root ts))) := by
    induction ps generalizing s with
    | nil => simp
    | cons p ps ih =>
      rw [List.foldl_cons,ih,Summary.selected_add]
      cases s.selected k <;> by_cases eq : p.key = k <;> simp [eq]
  unfold summary firstValue
  rw [go]
  rfl

private theorem Summary.lookup (s : Summary) (k : String) :
    (Glimmer.Json.mkObj (s.members.map Member.decoded)).lookup k =
      (s.selected k).map (fun m => m.decoded.2) := by
  simp [Glimmer.Json.mkObj,Glimmer.Json.lookup,selected,← Array.find?_toList]

  rw [← List.map_reverse,List.find?_map]
  change (((s.selected k).map Member.decoded).bind fun x => some x.2) =
    (s.selected k).map (fun m => m.decoded.2)
  cases s.selected k <;> rfl

/-- A wire string denotes the unmodified text. An explicit JSON field
denotes the result of decoding the raw text on its own. -/
def Parameter.value? (p : Parameter) (root : Json) : Option Json :=
  match p.flag with
  | .string => some (.str p.raw)
  | .json => (Glimmer.Json.parse p.raw).toOption
  | .unspecified => (Glimmer.Json.parse (p.asMember root).value).toOption

private theorem Parameter.value_eq (p : Parameter) (root : Json) :
    p.value? root = (Glimmer.Json.parse (p.asMember root).value).toOption := by
  cases hf : p.flag with
  | string => rw [value?,hf,asMember,string_decodes _ _ hf]; rfl
  | json => rw [value?,hf,asMember,(json_spelling _ _ hf).1]
  | unspecified => rw [value?,hf]

theorem Invocation.lookup_exact (inv : Invocation) (ts : Tools) (k : String)
    (ok : (inv.summary ts).valid = true) :
    let j := Glimmer.Json.mkObj ((inv.summary ts).members.map Member.decoded)
    j.lookup k = (inv.firstValue k).bind (·.value? (inv.root ts)) ∧
      (j.lookup k).isSome = (inv.firstValue k).isSome := by
  dsimp only
  rw [Summary.lookup,inv.selected]
  cases eq : inv.firstValue k with
  | none => exact ⟨rfl,rfl⟩
  | some p =>
    have sel := inv.selected ts k
    rw [eq] at sel
    have mem : p.asMember (inv.root ts) ∈ (inv.summary ts).members :=
      List.mem_reverse.mp (List.mem_of_find?_eq_some sel)
    have dec := (inv.summary ts).decodes (inv.sound ts) ok _ mem
    simp only [Option.map_some, Option.bind_some, Parameter.value_eq, dec]
    exact ⟨rfl,rfl⟩

end Spec

namespace Parser
open Spec
variable (v : Vocab) (ts : Tools) (m : Mode) (chunks : List (Array TokenId)) (e : Option End)
         (i : Nat) (c : Call)
         (found : ((new v ts m).collected chunks e).output.calls[i]? = some c)
         (ok : c.complete = true)
include found ok

theorem object_fields :
    ∃ inv, (Spec.run v ts m (flatten chunks) e).document.archive[i]? = some inv ∧
      c.object? = some (Glimmer.Json.mkObj ((inv.summary ts).members.map Member.decoded)) ∧
      ∀ f ∈ (inv.summary ts).members, Glimmer.Json.parse f.value = .ok f.decoded.2 := by
  obtain ⟨inv,entry,rfl,valid⟩ := (complete_iff v ts m chunks e i c).mp ⟨found,ok⟩
  have sound := inv.sound ts
  refine ⟨inv,entry,?_,Summary.decodes _ sound valid⟩
  exact (Call.object_iff _ _).mpr ⟨ok,Summary.object_exact _ sound valid,_,rfl⟩

/-- Public key lookup on any complete call returns exactly the first
occurrence's standalone value. A key is absent iff it was never supplied. -/
theorem lookup_exact (k : String) :
    let source := (Spec.run v ts m (flatten chunks) e).document.archive[i]?
    let result := c.object?.bind (fun j => j.lookup k)
    result = source.bind (fun inv => (inv.firstValue k).bind (·.value? (inv.root ts))) ∧
      result.isSome = (source.bind (·.firstValue k)).isSome := by
  obtain ⟨inv,entry,obj,_⟩ := object_fields v ts m chunks e i c found ok
  obtain ⟨inv',entry',_,valid⟩ := (complete_iff v ts m chunks e i c).mp ⟨found,ok⟩
  rw [entry] at entry'
  cases entry'
  dsimp only
  rw [entry,obj]
  exact inv.lookup_exact ts k valid

/-- Relate a public preview directly to a later public object, even if
the packetization changed, the name was unknown, or a key was repeated. -/
theorem preview_object (xs : List (Array TokenId)) (pre : flatten xs <+: flatten chunks)
    {a : Call} {p : Preview}
    (old : ((new v ts m).collected xs none).output.calls[i]? = some a) (hp : a.preview = some p) :
    ∃ raw j, p.raw.toList <+: String.toList raw ∧
      c.object?.bind (fun o => o.lookup p.key) = some j ∧
      (p.flag = .string → j = .str raw) ∧
      (p.flag = .json → Glimmer.Json.parse raw = .ok j) := by
  have closed := (Bool.and_eq_true _ _ |>.mp ok).1
  obtain ⟨inv,raw,entry,_,f,growth⟩ := preview_closed v ts m xs chunks pre e old hp found closed
  obtain ⟨value,present⟩ := lookup_exact v ts m chunks e i c found ok p.key
  simp only [entry,Option.bind_some,f] at value present
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp present
  refine ⟨raw,j,growth,hj,?_,?_⟩
  · intro flag
    rw [hj,Parameter.value?] at value
    simpa [flag] using value
  · intro flag
    rw [hj,Parameter.value?] at value
    cases h : Glimmer.Json.parse raw <;> simp [flag,h,Except.toOption] at value ⊢
    exact value.symm

end Parser

open Spec.Template

/-- The decoded object contains the original ordered keys, including
whitespace. Each value is either the exact string or standalone JSON. -/
theorem Parser.template_object (v : Vocab) (ts : Tools) (m : Mode)
    (chunks : List (Array TokenId)) (e : Option End) (msg : Message) (r : End)
    (valid : msg.Valid)
    (source : Spec.expand v (flatten chunks) ++ Spec.terminate e = Spec.Template.wire msg m r)
    (i : Nat) (u : Use) (atI : msg.calls[i]? = some u) :
    ∃ c, ((new v ts m).collected chunks e).output.calls[i]? = some c ∧
      c.object? = some (Glimmer.Json.mkObj (u.args.map fun a =>
        (a.key, if a.string then .str (spell a.value)
                else (Glimmer.Json.parse (spell a.value)).toOption.getD .null))) := by
  have h := template_roundtrip v ts m chunks e msg r valid source
  obtain ⟨c, found, _, _, body, ok, _⟩ := h.call i u atI
  have hu := valid u (List.mem_of_getElem? atI)
  obtain ⟨_, _, text, complete, _⟩ := u.observed hu ts i
  have good : (u.toInvocation.summary ts).valid = true := complete
  have obj := Spec.Summary.object_exact _ (u.toInvocation.sound ts) good
  refine ⟨c, found, (Call.object_iff _ _).mpr ⟨ok, ?_, _, rfl⟩⟩
  rw [body, ← text]
  rw [u.members_exact hu] at obj
  refine obj.trans ?_
  rw [List.map_map]
  congr 2
  apply List.map_congr_left
  intro a _
  cases b : a.string <;> simp [Argument.expected, Spec.Member.decoded, b, Glimmer.Json.parse_quote, Except.toOption]

end DeepSeek
