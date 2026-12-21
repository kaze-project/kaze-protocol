import DeepSeek.Spec.Emit
import DeepSeek.Writer
import Glimmer.Proof.JsonPrefix
import Kaze.Proof.Stream

/-!
The abstract document contains all previous fields. In the live parser
these reduce to a key set, a validity bit and, for explicit JSON, a cursor.
-/
namespace DeepSeek.Spec
open Kaze
open Glimmer (Hint)

@[simp] theorem Invocation.root_add (inv : Invocation) (p : Parameter) (ts : Tools) :
    (inv.add p).root ts = inv.root ts := rfl

@[simp] theorem Invocation.info_add (inv : Invocation) (p : Parameter) (ts : Tools) :
    (inv.add p).info ts = inv.info ts := rfl

@[simp] theorem Invocation.summary_add (inv : Invocation) (p : Parameter) (ts : Tools) :
    (inv.add p).summary ts = Summary.add (inv.root ts) (inv.summary ts) p := by
  simp only [summary, root, info, add, List.foldl_append, List.foldl_cons, List.foldl_nil]

@[simp] theorem Parameter.member_key (p : Parameter) (h : Hint) :
    (p.member h).key = p.key := by unfold member; split <;> rfl

theorem Summary.add_keys (r : Json) (s : Summary) (p : Parameter) :
    (s.add r p).keys = if s.keys.contains p.key then s.keys else s.keys ++ [p.key] := by
  unfold add
  split <;> simp [keys]

theorem Summary.add_valid (r : Json) (s : Summary) (p : Parameter) :
    (s.add r p).valid =
      if s.keys.contains p.key then s.valid
      else s.valid && (p.member (Glimmer.Schema.property r p.key).hint).kind.isSome := by
  unfold add
  split <;> simp [valid]

def compressValue (enc : Encoding) (s : String) : Value :=
  match enc with
  | .quoted => .quoted
  | .verbatim => .json (Glimmer.JsonText.Cursor.run {} s)
  | .infer => .infer s

theorem compressValue_empty (e : Encoding) : compressValue e "" = Value.init e := by
  cases e <;> simp [compressValue, Value.init, Glimmer.JsonText.Cursor.run,
    String.foldl_eq_foldl_toList]

theorem compressValue_append (e : Encoding) (s t : String) :
    compressValue e (s ++ t) = (compressValue e s).append t := by
  cases e <;> simp [Value.append, compressValue, Glimmer.JsonText.Cursor.run_append]

theorem compressValue_encoding (e : Encoding) (s : String) :
    (compressValue e s).encoding = e := by cases e <;> rfl

theorem compressValue_finish (p : Parameter) (h : Hint) :
    (compressValue (p.flag.encoding h) p.raw).finish h =
      ((p.member h).kind, match p.flag.encoding h with
        | .quoted => "\""
        | .verbatim => ""
        | .infer => (p.member h).value) := by
  unfold Parameter.member
  cases p.flag.encoding h <;> rfl

def compactWriter (ts : Tools) (d : Document) : Writer :=
  match d.current with
  | .gap => .between d.index
  | .call inv =>
    let s := inv.summary ts
    .call d.index (inv.root ts) (.ofList s.keys) s.valid .idle
  | .value inv p =>
    let root := inv.root ts
    let s := inv.summary ts
    let keys := Std.HashSet.ofList s.keys
    if s.keys.contains p.key then .call d.index root keys s.valid .duplicate
    else
      let hint := (Glimmer.Schema.property root p.key).hint
      .call d.index root (keys.insert p.key) s.valid
        (.active p.key hint (compressValue (p.flag.encoding hint) p.raw))

private theorem add_key (xs : List String) (k : String) :
    Std.HashSet.ofList (xs ++ [k]) = (Std.HashSet.ofList xs).insert k := by
  rw [Std.HashSet.ofList_eq_insertMany_empty, Std.HashSet.insertMany_append,
    Std.HashSet.insertMany_list_singleton, ← Std.HashSet.ofList_eq_insertMany_empty]

theorem writer_refines (ts : Tools) :
    Rule.Refines (emit ts) (Writer.step ts) (compactWriter ts) := by
  rintro ⟨r,t,xs,c,n⟩ x
  cases c with
  | gap =>
    cases x with
    | text ch => cases ch <;> rfl
    | invoke =>
      simp [emit, compactWriter, Document.index, Invocation.summary, Invocation.root,
        Summary.initial, Summary.keys, Summary.valid, Writer.step, Prod.map]
    | _ => rfl
  | call inv =>
    cases x with
    | text ch => cases ch <;> rfl
    | parameter =>
      simp only [emit, opening, Prod.map, id_eq, compactWriter, Writer.step, Writer.beginField,
        Std.HashSet.contains_ofList, Std.HashSet.isEmpty_ofList, compressValue_empty]
      split <;> rfl
    | endInvoke =>
      simp [emit, compactWriter, Prod.map, Document.index, Summary.missing, Writer.step,
        Std.HashSet.contains_ofList]
    | _ => rfl
  | value inv p =>
    cases x with
    | text ch => cases ch <;> simp only [emit, compactWriter, Prod.map, id_eq] <;> rfl
    | data s =>
      simp only [emit, compactWriter, Prod.map, id_eq, payload]
      split
      · rfl
      · simp only [Writer.step, Document.index, compressValue_append, compressValue_encoding]
    | endParameter =>
      simp only [emit, compactWriter, Prod.map, id_eq, ending,
        Invocation.summary_add, Invocation.root_add, Summary.add_keys, Summary.add_valid]
      split
      · rfl
      · simp only [Writer.step, Document.index, compressValue_finish, add_key, Writer.endField]
        rfl
    | _ => simp only [emit, compactWriter, Prod.map, id_eq]; split <;> rfl

theorem write_word (ts : Tools) (xs : List Item) :
    Prod.map (compactWriter ts) id (Rule.trace (emit ts) {} xs) =
      Rule.trace (Writer.step ts) Writer.start xs :=
  (writer_refines ts).trace_eq {} xs

end DeepSeek.Spec
