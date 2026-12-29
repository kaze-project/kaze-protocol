import Glm53.Generation
import Glm53.Proof.Decoded
import Glm53.Proof.Clean

/-! Liveness of the token mask and its relation to the streaming parser. -/
namespace Glm53.Generation
open Glimmer (Utf8)
open Kaze

theorem run_append (q : State) (a b : List Octet) :
    run q (a ++ b) = (run q a).bind (fun r => run r b) := by
  induction a generalizing q with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, run]
    cases step q x with
    | none => rfl
    | some r => exact ih r

/-- Every byte has a singleton spelling, including UTF-8 continuation bytes. -/
def Covers (v : Vocab) : Prop :=
  ∀ b, ∃ id, Spec.piece v id = [.byte b]

def Live (v : Vocab) (q : State) : Prop :=
  ∃ ids, run q (Spec.expand v ids) = some []

private theorem prepend (v : Vocab) (id : TokenId) {q r : State}
    (h : run q (Spec.piece v id) = some r) (live : Live v r) : Live v q := by
  obtain ⟨ids, e⟩ := live
  exact ⟨id :: ids, by simp [Spec.expand, run_append, h] at *; exact e⟩

private theorem byte (v : Vocab) (cover : Covers v) (b : UInt8) {q r : State}
    (h : step q (.byte b) = some r) (live : Live v r) : Live v q := by
  obtain ⟨id, e⟩ := cover b
  exact prepend v id (by rw [e,run,h]; rfl) live

private theorem complete_utf8 (v : Vocab) (cover : Covers v) (rest : State)
    (done : Live v rest) (u : Utf8) : Live v (.capture u :: rest) := by
  have ready : Live v (.capture .ready :: rest) := prepend v 154850 rfl done
  have three (a b c : UInt8) : Live v (.capture (.three a b c) :: rest) :=
    byte v cover 128 rfl ready
  have two (a b : UInt8) : Live v (.capture (.two a b) :: rest) := by
    by_cases h : a < 240
    · exact byte v cover 128
        (by simp [step,decode,Utf8.ingest,h,Utf8.scalar,Utf8.cont,Utf8.between,asGlyph]) ready
    · exact byte v cover 128
        (by simp [step,decode,Utf8.ingest,h,Utf8.cont,Utf8.between]) (three a b 128)
  cases u with
  | ready => exact ready
  | three => exact three ..
  | two => exact two ..
  | one a =>
    let b : UInt8 := if a == 224 then 160 else if a == 240 then 144 else 128
    have second : Utf8.second a b = true := by
      rw [Utf8.second_iff]
      simp [b,Glimmer.Spec.lower,Glimmer.Spec.upper,← UInt8.toNat_inj]
      repeat' split
      all_goals simp <;> omega
    by_cases h : a < 224
    · exact byte v cover b (by simp [step,decode,Utf8.ingest,second,h,Utf8.scalar,asGlyph]) ready
    · exact byte v cover b (by simp [step,decode,Utf8.ingest,second,h]) (two a b)

/-- No accepted partial state is a dead end, even inside an unfinished scalar. -/
theorem live (v : Vocab) (cover : Covers v) (q : State) : Live v q := by
  induction q with
  | nil => exact ⟨[], rfl⟩
  | cons a rest ih =>
    cases a with
    | byte b => exact byte v cover b (by simp [step]) ih
    | mark m => exact prepend v m.id (by cases m <;> rfl) ih
    | capture u => exact complete_utf8 v cover rest ih u

theorem can_finish (v : Vocab) (cover : Covers v) (q : State) (xs : List Octet) :
    (run q xs).isSome = true ↔ ∃ ids, run q (xs ++ Spec.expand v ids) = some [] := by
  simp only [run_append]
  cases h : run q xs with
  | none => simp
  | some r => exact iff_of_true rfl (live v cover r)

theorem accepts_iff (s : Shape) (v : Vocab) (ids : List TokenId) :
    accepts s v ids = true ↔ run (initial s) (Spec.expand v ids) = some [] := by
  simp [accepts, Option.any_eq_true]

/-- No premature EOS. Every non-stop candidate must leave at least one
complete token continuation, and all such candidates are allowed. -/
theorem allowed_iff (v : Vocab) (cover : Covers v) (q : State) (id : TokenId) :
    allowed v q id = true ↔
      match control id with
      | .finish _ => q = []
      | _ => ∃ suffix, run q (Spec.expand v (id :: suffix)) = some [] := by
  unfold allowed
  cases control id with
  | finish => simp
  | tag | invalid => exact can_finish v cover q (Spec.piece v id)

private theorem run_literal (s : String) (q : State) (xs : List Octet) :
    run ((Part.literal s).atoms ++ q) xs = some [] ↔
      ∃ tail, xs = Spec.bytes s ++ tail ∧ run q tail = some [] := by
  simp only [Part.atoms, Spec.bytes]
  induction s.toByteArray.data.toList generalizing xs with
  | nil => simp
  | cons b bs ih =>
    cases xs with
    | nil => simp [run]
    | cons x xs =>
      cases x with
      | ctrl => simp [run,step]
      | byte c =>
        by_cases eq : b = c
        · subst c; simp [run, step, ih]
        · simp [run, step, eq, Ne.symm eq]

private theorem run_mark (m : Mark) (q : State) (xs : List Octet) :
    run (.mark m :: q) xs = some [] ↔
      ∃ tail, xs = .ctrl (control m.id) :: tail ∧ run q tail = some [] := by
  cases xs with
  | nil => simp [run]
  | cons x xs =>
    cases x with
    | byte => simp [run,step]
    | ctrl c =>
      by_cases h : c = control m.id <;> simp [run,step,h] <;> grind

/-- Value bytes are data even if they spell a control token. -/
def Payload (u : Utf8) (bs : List UInt8) (cs : List Char) : Prop :=
  Rule.trace decode u (bs.map Octet.byte) = (.ready, cs.map Glyph.char)

private theorem capture_of_run (q : State) (u : Utf8) (xs : List Octet)
    (h : run (.capture u :: q) xs = some []) :
    ∃ bs cs rest, xs = bs.map Octet.byte ++ .ctrl (.tag .endValue) :: rest ∧
      Payload u bs cs ∧ run q rest = some [] := by
  induction xs generalizing u with
  | nil => simp [run] at h
  | cons x xs ih =>
    rw [run] at h
    cases x with
    | ctrl c =>
      cases c <;> try contradiction
      rename_i t
      cases t <;> try contradiction
      cases u <;> try contradiction
      exact ⟨[],[],xs,rfl,rfl,h⟩
    | byte b =>
      simp only [step] at h
      split at h
      · rename_i v e
        obtain ⟨bs,cs,tail,eq,hb,r⟩ := ih v h
        refine ⟨b::bs,cs,tail,by simp [eq],?_,r⟩
        unfold Payload at *; simp [Rule.trace,e,hb]
      · rename_i v c e
        obtain ⟨bs,cs,tail,eq,hb,r⟩ := ih v h
        refine ⟨b::bs,c::cs,tail,by simp [eq],?_,r⟩
        unfold Payload at *; simp [Rule.trace,e,hb]
      · contradiction

private theorem run_capture (u : Utf8) (q : State) (bs : List UInt8) (cs : List Char)
    (h : Payload u bs cs) :
    run (.capture u :: q) (bs.map Octet.byte ++ [.ctrl (.tag .endValue)]) = some q := by
  unfold Payload at h
  induction bs generalizing u cs with
  | nil =>
    simp at h
    rw [h.1]
    rfl
  | cons b bs ih =>
    have shape : (decode u (.byte b)).2 = [] ∨ ∃ g, (decode u (.byte b)).2 = [g] := by
      cases u <;> simp [decode,Utf8.ingest]
      all_goals repeat' split
      all_goals simp [Utf8.scalar,Utf8.reject]
    obtain ⟨v,gs,e⟩ : ∃ v gs, decode u (.byte b) = (v,gs) := ⟨_,_,rfl⟩
    rw [e] at shape
    change gs = [] ∨ ∃ g, gs = [g] at shape
    simp only [List.map_cons,Rule.trace,e] at h
    simp only [List.map_cons,List.cons_append,run,step,e]
    rcases shape with rfl | ⟨g,rfl⟩
    · apply ih v cs
      simp at h; exact Prod.ext h.1 h.2
    · cases cs with
      | nil => simp at h
      | cons c cs =>
        simp at h
        rw [h.2.1]
        apply ih v cs
        exact Prod.ext h.1 h.2.2

/-- Source arguments follow the required array. Their bytes may be split
anywhere. The controls here are distinct from all ordinary bytes. -/
inductive Fields : List String → List Octet → List Spec.Argument → Prop where
  | nil : Fields [] [.ctrl (.tag .endCall)] []
  | cons (k : String) {ks xs args bs cs}
      (value : Payload .ready bs cs) (more : Fields ks xs args) :
      Fields (k :: ks) (.ctrl (.tag .key) :: (Spec.bytes k ++
        .ctrl (.tag .endKey) :: .ctrl (.tag .value) :: (bs.map Octet.byte ++
        .ctrl (.tag .endValue) :: xs))) (⟨k,String.ofList cs⟩ :: args)

def Writes (s : Shape) (xs : List Octet) (args : List Spec.Argument) : Prop :=
  ∃ rest, xs = .ctrl (.tag .call) :: (Spec.bytes s.name ++ rest) ∧ Fields s.keys rest args

private def fields (ks : List String) : State :=
  (ks.flatMap field).flatMap Part.atoms ++ [.mark .endCall]

private theorem fields_cons (k : String) (ks : List String) :
    fields (k :: ks) = .mark .key :: ((Part.literal k).atoms ++
      .mark .endKey :: .mark .value :: .capture .ready :: fields ks) := by
  simp [fields,field,Part.atoms]

private theorem fields_iff (ks : List String) (xs : List Octet) :
    run (fields ks) xs = some [] ↔ ∃ args, Fields ks xs args := by
  induction ks generalizing xs with
  | nil =>
    change run [.mark .endCall] xs = some [] ↔ _
    rw [run_mark]
    constructor
    · rintro ⟨rest,rfl,h⟩
      cases rest with
      | nil => exact ⟨[],.nil⟩
      | cons x rest => cases x <;> contradiction
    · rintro ⟨args,h⟩
      cases h; exact ⟨[],rfl,rfl⟩
  | cons k ks ih =>
    rw [fields_cons,run_mark]
    simp only [run_literal,run_mark]
    constructor
    · rintro ⟨_,rfl,_,rfl,_,rfl,_,rfl,h⟩
      obtain ⟨bs,cs,rest,rfl,pay,ok⟩ := capture_of_run _ _ _ h
      obtain ⟨args,more⟩ := (ih rest).mp ok
      exact ⟨_,.cons k pay more⟩
    · rintro ⟨args,h⟩
      cases h with
      | @cons _ _ rest args bs cs pay more =>
        refine ⟨_,rfl,_,rfl,_,rfl,_,rfl,?_⟩
        rw [show (Octet.ctrl (.tag .endValue) :: rest) = [_] ++ rest from rfl,
          ← List.append_assoc, run_append, run_capture _ _ _ _ pay]
        exact (ih rest).mpr ⟨args,more⟩

theorem accepts_writes (s : Shape) (v : Vocab) (ids : List TokenId) :
    accepts s v ids = true ↔ ∃ args, Writes s (Spec.expand v ids) args := by
  have start : initial s = .mark .call :: ((Part.literal s.name).atoms ++ fields s.keys) := by
    simp [initial, program, fields, Part.atoms]
  rw [accepts_iff,start,run_mark]
  simp only [run_literal, fields_iff, Writes]
  constructor
  · rintro ⟨_,eq,rest,er,args,h⟩; subst_vars; exact ⟨args,rest,eq,h⟩
  · rintro ⟨args,rest,eq,h⟩; exact ⟨_,eq,rest,rfl,args,h⟩

def typed (p : Spec.Argument) : Template.Field :=
  ⟨Template.plain p.key, Template.plain p.raw⟩

def turn (s : Shape) (args : List Spec.Argument) : Template.Turn :=
  { calls := [⟨s.name, args.map typed⟩] }

private theorem payload_trace {bs cs} (h : Payload .ready bs cs) :
    Rule.trace Spec.unicode [] (bs.map Octet.byte) = ([],cs.map Glyph.char) := by
  have ok := decode_refines.trace_eq .ready (bs.map Octet.byte)
  unfold Payload at h
  rw [h] at ok
  exact ok.symm

private theorem Fields.keys {ks xs args} (h : Fields ks xs args) :
    args.map Spec.Argument.key = ks := by
  induction h <;> simp_all

private theorem trace_tag (t : Tag) (rest : List Octet) :
    Rule.trace Spec.unicode [] (.ctrl (.tag t) :: rest) =
    Prod.map id (List.cons (.tag t)) (Rule.trace Spec.unicode [] rest) := rfl

private theorem wire_tag (t : Tag) (rest : Template.Text) :
    Template.wire (.tag t :: rest) = .ctrl (.tag t) :: Template.wire rest := rfl

private theorem Fields.trace {ks xs args} (h : Fields ks xs args) :
    Rule.trace Spec.unicode [] xs =
      Rule.trace Spec.unicode [] (Template.wire
        ((args.map typed).flatMap Template.Field.render ++ [.tag .endCall])) := by
  induction h with
  | nil => rfl
  | @cons k ks xs args bs cs val more ih =>
    simp only [List.map_cons, List.flatMap_cons, List.append_assoc, Template.Field.render,
      typed, List.cons_append, List.nil_append, wire_tag, Template.wire_append, Template.wire_plain,
      trace_tag, Rule.trace_append, Spec.decode_string, payload_trace val, String.toList_ofList] at *
    rw [ih]

private theorem Writes.trace {s xs args} (h : Writes s xs args) :
    Rule.trace Spec.unicode [] xs =
      Rule.trace Spec.unicode [] (Template.wire (turn s args).implicitRender) := by
  obtain ⟨rest,rfl,fields⟩ := h
  change _ = Rule.trace Spec.unicode [] (.ctrl (.tag .call) ::
    Template.wire (Template.plain s.name ++
      (args.map typed).flatMap Template.Field.render ++ [.tag .endCall] ++ []))
  rw [List.append_nil,List.append_assoc, Template.wire_append,Template.wire_plain,trace_tag,trace_tag]
  simp only [Rule.trace_append,Spec.decode_string,fields.trace]

private theorem all_fields (args : List Spec.Argument)
    (unique : (args.map Spec.Argument.key).Nodup) (seen : List String)
    (fresh : ∀ a ∈ args, a.key ∉ seen) : Spec.firstFields seen args = args := by
  induction args generalizing seen with
  | nil => rfl
  | cons a args ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    simp only [Spec.firstFields,List.contains_iff_mem,ite_eq_right (fresh a (.head _))]
    rw [ih unique.2]
    intro b h
    simp [fresh b (.tail _ h)]
    exact fun eq => unique.1 (List.mem_map.mpr ⟨b,h,eq⟩)

def object (args : List Spec.Argument) : Json :=
  .obj (args.map fun p => (p.key, Glimmer.Json.str p.raw)).toArray

private theorem decoded (ts : Tools) (s : Shape) (args : List Spec.Argument)
    (unique : (args.map Spec.Argument.key).Nodup)
    (strings : ∀ a ∈ args, (Property.get (schemaOf ts s.name) a.key).plan = .string) :
    ((Spec.Invocation.mk s.name args).closed ts 0).decoded? = some (object args) := by
  rw [Call.decoded?,ite_eq_left (by rfl),Spec.arguments_eq,← Json.parse,Spec.object_pairs]
  simp only [Spec.pairs,all_fields args unique [] (by simp),object,Except.toOption]
  congr 3
  exact List.map_congr_left fun a h => Spec.string_pair _ a (strings a h)

/-- The actual streaming parser recovers the declared name and ordered
object on every chunking. The payload text comes from the source word. -/
theorem preserves {ts : Tools} (c : Choice ts) (v : Vocab)
    (chunks : List (Array TokenId)) (e : Option End) (args : List Spec.Argument)
    (h : Writes c.val (Spec.expand v (Parser.flatten chunks)) args) :
    let r := (Parser.new v ts).collected chunks e
    r.status.fault = none ∧ ∃ call, r.output.calls = #[call] ∧ call.name = c.val.name ∧
      call.complete = true ∧ call.clean = true ∧ call.decoded? = some (object args) := by
  have keys : args.map Spec.Argument.key = c.val.keys := by
    obtain ⟨_,_,fs⟩ := h
    exact fs.keys
  have ok := c.property
  simp [Shape.compatible,Property.mismatch,and_assoc] at ok
  obtain ⟨known,name,letters,unique,req,props⟩ := ok
  have mem (a : Spec.Argument) (ha : a ∈ args) : a.key ∈ c.val.keys :=
    keys ▸ List.mem_map_of_mem ha
  have strings (a : Spec.Argument) (ha : a ∈ args) := (props a.key (mem a ha)).2.1
  have nodup : (args.map Spec.Argument.key).Nodup := keys.symm ▸ unique
  have safe : (turn c.val args).Safe ts := by
    refine ⟨by simp [turn, Template.bodySafe], by simp [turn, Template.bodySafe], ?_⟩
    intro a ha
    simp [turn] at ha
    subst a
    refine ⟨name, by simpa [Template.nameChar] using letters, ?_⟩
    intro f hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    refine ⟨by simp [typed,Template.plain,Template.fieldSafe,Template.allows],
            by simp [typed,Template.plain,Template.fieldSafe,Template.allows], ?_⟩
    simp [typed, Spec.valid, strings p hp]
  have result : (Parser.new v ts).collected chunks e = (turn c.val args).expected ts e := by
    have same : Spec.run v ts (Parser.flatten chunks) e =
        Spec.derive ts (Template.wire (turn c.val args).implicitRender ++ Spec.ending e) := by
      simp only [Spec.run,Spec.derive,Rule.trace_append Spec.unicode,h.trace]
    have info := Template.derive_render ts _ _ e
      (Template.render_implicit ts _ safe rfl (by simp [turn]))
    simp only [Parser.collected_correct, Spec.meaning, same, info.1, info.2]
    exact Template.result _ _ _ _ (by simp)
  dsimp only
  rw [result]
  let inv : Spec.Invocation := ⟨c.val.name,args⟩
  have checked : Spec.Checked ts inv := by
    refine ⟨known,nodup,?_,?_⟩
    · intro a ha
      obtain ⟨no,plan,allow⟩ := props a.key (mem a ha)
      exact ⟨no,by simp [Spec.value,inv,plan,Spec.stringValue,allow]⟩
    · simp [inv,keys,req]
  refine ⟨rfl, inv.closed ts 0, ?_, rfl, rfl, (Spec.checked_iff ..).mpr checked,
    decoded ts c.val args nodup strings⟩
  have fields : (args.map typed).map Template.Field.argument = args := by
    simp [List.map_map,Function.comp_def,typed,Template.Field.argument]
  simp [Template.Turn.expected, turn, Template.Call.invocation, fields, inv]

/-- Independent language of the selected tools. A word has no stop ID. -/
def Valid {ts : Tools} (cs : List (Choice ts)) (v : Vocab) (ids : List TokenId) : Prop :=
  ∃ c ∈ cs, ∃ args, Writes c.val (Spec.expand v ids) args

private theorem extends_iff {ts : Tools} (cs : List (Choice ts)) (v : Vocab)
    (ids tail : List TokenId) :
    Valid cs v (ids ++ tail) ↔
      ∃ q ∈ residuals cs v ids, run q (Spec.expand v tail) = some [] := by
  simp only [Valid,← accepts_writes, accepts_iff]
  simp only [Spec.expand, List.flatMap_append,run_append,
    residuals,List.mem_filterMap,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨c,hc,q,hq,ok⟩
    exact ⟨q,⟨c,hc,hq⟩,ok⟩
  · rintro ⟨q,⟨c,hc,hq⟩,ok⟩
    exact ⟨c,hc,q,hq,ok⟩

/-- Exact next-token mask over all tools, including shared name prefixes.
All three stop IDs are legal exactly at a complete call. -/
theorem mask_iff {ts : Tools} (cs : List (Choice ts)) (v : Vocab) (cover : Covers v)
    (ids : List TokenId) (id : TokenId) :
    permits v (residuals cs v ids) id = true ↔
      match control id with
      | .finish _ => Valid cs v ids
      | _ => ∃ tail, Valid cs v (ids ++ id :: tail) := by
  simp only [permits,List.any_eq_true,allowed_iff v cover]
  cases control id with
  | finish => simpa [Spec.expand,run] using (extends_iff cs v ids []).symm
  | tag | invalid =>
    simp only [extends_iff]
    exact ⟨fun ⟨q,h,tail,ok⟩ => ⟨tail,q,h,ok⟩, fun ⟨tail,q,h,ok⟩ => ⟨q,h,tail,ok⟩⟩

private theorem payload_bytes (s : String) :
    Payload .ready s.toByteArray.data.toList s.toList := by
  have eq := decode_refines.trace_eq .ready (Spec.bytes s)
  change Prod.map Utf8.pending id _ = Rule.trace Spec.unicode [] (Spec.bytes s) at eq
  rw [Spec.decode_string] at eq
  change Rule.trace decode .ready (Spec.bytes s) = _
  cases h : Rule.trace decode .ready (Spec.bytes s) with
  | mk u xs =>
    rw [h] at eq
    cases u <;> simp [Prod.map,Utf8.pending] at eq
    exact congrArg _ eq

private theorem render_fields (args : List Spec.Argument) :
    Fields (args.map Spec.Argument.key) (Template.wire
      ((args.map typed).flatMap Template.Field.render ++ [.tag .endCall])) args := by
  induction args with
  | nil => exact .nil
  | cons a args ih =>
    simp only [List.map_cons, List.flatMap_cons, List.append_assoc, Template.Field.render,
      typed, List.cons_append, List.nil_append, wire_tag, Template.wire_append, Template.wire_plain] at *
    simpa only [String.ofList_toList,Spec.bytes] using Fields.cons a.key (payload_bytes a.raw) ih

/-- Every ordinary BPE segmentation of the canonical template is admitted,
including arbitrary Unicode, empty values and literal tag spellings. -/
theorem canonical (s : Shape) (v : Vocab) (ids : List TokenId) (args : List Spec.Argument)
    (keys : args.map Spec.Argument.key = s.keys)
    (wire : Spec.expand v ids = Template.wire (turn s args).implicitRender) :
    Writes s (Spec.expand v ids) args := by
  rw [wire]
  refine ⟨_,?_,keys ▸ render_fields args⟩
  simp [turn, Template.Turn.implicitRender, Template.Call.render, Template.wire_append, wire_tag]

/-- The mask's permission to stop suffices to run the recovery theorem. -/
theorem stop_preserves {ts : Tools} (cs : List (Choice ts)) (v : Vocab) (cover : Covers v)
    (chunks : List (Array TokenId)) (id : TokenId) (e : End)
    (stop : control id = .finish e)
    (ok : permits v (residuals cs v (Parser.flatten chunks)) id = true) :
    let r := (Parser.new v ts).collected chunks (some e)
    r.status.fault = none ∧ ∃ c ∈ cs, ∃ args call,
      Writes c.val (Spec.expand v (Parser.flatten chunks)) args ∧
      r.output.calls = #[call] ∧ call.name = c.val.name ∧ call.complete = true ∧
      call.clean = true ∧ call.decoded? = some (object args) := by
  rw [mask_iff cs _ cover, stop] at ok
  obtain ⟨c,mem,args,w⟩ := ok
  obtain ⟨good,call,h⟩ := preserves c v chunks (some e) args w
  exact ⟨good,c,mem,args,call,w,h⟩

end Glm53.Generation
