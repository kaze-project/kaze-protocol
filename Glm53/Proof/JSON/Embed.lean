import Glm53.Proof.JSON.Walk

/-! Embed the decoder of a standalone value in a new outer object frame.
An emitted top-level value goes to the current key of that frame. -/
namespace Glm53.JSON
open Glimmer.JsonText Glimmer.Json.Internal

abbrev Pairs := Array (String × Json)

def inner : Phase → Prop
  | .firstKey | .key | .colon | .firstElem | .str true _ => True
  | _ => False

def textFree : Phase → Prop
  | .num _ | .str .. => False
  | _ => True

structure Good (n : Nat) (p : Phase) (b : Builder) : Prop where
  depth : b.stack.length = n
  position : inner p → n ≠ 0
  text : textFree p → b.text = ""

def insertFrame (ps : Pairs) (key : String) (b : Builder) : Builder :=
  {b with result := .null, stack := b.stack ++ [.object ps key]}

def embed (ps : Pairs) (key : String) (p : Phase) (b : Builder) : Builder :=
  match p with
  | .after =>
    if b.stack.isEmpty then insertFrame (ps.push (key,b.result)) "" b else insertFrame ps key b
  | _ => insertFrame ps key b

def Changes (ps : Pairs) (key : String) (p : Phase) (b : Builder) (n : Nat) (q : Phase)
    (f : Builder → Builder) : Prop :=
  Good n q (f b) ∧ f (embed ps key p b) = embed ps key q (f b)

namespace Changes
variable {ps : Pairs} {k : String} {p q : Phase} {b : Builder} {n : Nat}

theorem same (ok : Good n p b) : Changes ps k p b n p id := ⟨ok,rfl⟩

theorem thenDo {g f : Builder → Builder} {t : Phase} {m : Nat}
    (a : Changes ps k p b n q f) (b' : Changes ps k q (f b) m t g) :
    Changes ps k p b m t (fun z => g (f z)) :=
  ⟨b'.1,by simp only [a.2,b'.2]⟩

private theorem emit_len (b : Builder) (v : Json) :
    (b.emit v).stack.length = b.stack.length := by
  obtain ⟨_|⟨_|_,_⟩,_,_,_,_⟩ := b <;> rfl

private theorem emit_text (b : Builder) (v : Json) :
    (b.emit v).text = b.text := by
  obtain ⟨_|⟨_|_,_⟩,_,_,_,_⟩ := b <;> rfl

private theorem insert_emit (b : Builder) (v : Json) :
    (insertFrame ps k b).emit v = embed ps k .after (b.emit v) := by
  obtain ⟨_|⟨_|_,_⟩,_,_,_,_⟩ := b <;> rfl

theorem emitted (d : b.stack.length = n) (t : b.text = "") (v : Json) :
    Good n .after (b.emit v) :=
  ⟨(emit_len b v).trans d,fun e => False.elim e,fun _ => (emit_text b v).trans t⟩

theorem number (u : Numeral) (ok : Good n (.num u) b) :
    Changes ps k (.num u) b n .after Builder.number :=
  ⟨emitted (b := {b with text := ""}) ok.depth rfl _,insert_emit {b with text := ""} _⟩

theorem keyword (c : Char) (ok : Good n (.keyword [c]) b) :
    Changes ps k (.keyword [c]) b n .after (fun z => z.emit z.keyword) :=
  ⟨emitted ok.depth (ok.text trivial) _,insert_emit b _⟩

theorem string (ok : Good n (.str false .normal) b) :
    Changes ps k (.str false .normal) b n .after (fun z => z.endString false) :=
  ⟨emitted (b := {b with text := ""}) ok.depth rfl _,insert_emit {b with text := ""} _⟩

theorem endKey (ok : Good n (.str true .normal) b) :
    Changes ps k (.str true .normal) b n .colon (fun z => z.endString true) := by
  have ne := ok.position trivial
  obtain ⟨fs,v,t,h,w⟩ := b
  have dep : fs.length = n := ok.depth
  cases fs with
  | nil => simp at dep; omega
  | cons f fs =>
    cases f <;> simp only [List.length_cons] at dep
    · constructor
      · exact ⟨dep,fun _ => ne,fun _ => rfl⟩
      · rfl
    · exact ⟨⟨dep,fun _ => ne,fun _ => rfl⟩,rfl⟩

theorem close (ok : Good (n+1) p b) (free : textFree p) :
    Changes ps k p b n .after Builder.close := by
  have t := ok.text free
  have d := ok.depth
  have ins : embed ps k p b = insertFrame ps k b := by
    have ne : b.stack ≠ [] := by intro e; simp [e] at d
    cases p <;> simp [embed,ne]
  unfold Changes
  rw [ins]
  obtain ⟨fs,v,s,h,w⟩ := b
  cases fs with
  | nil => simp at d
  | cons f fs =>
    have len : fs.length = n := by simpa using d
    cases f with
    | array xs =>
      exact ⟨emitted (b := ⟨fs,v,s,h,w⟩) len t (.arr xs),
        insert_emit ⟨fs,v,s,h,w⟩ (.arr xs)⟩
    | object xs key =>
      exact ⟨emitted (b := ⟨fs,v,s,h,w⟩) len t (.obj xs),
        insert_emit ⟨fs,v,s,h,w⟩ (.obj xs)⟩

theorem deeper (ok : Good (n+1) p b) (free : textFree p) (q : Phase) :
    Changes ps k p b (n+1) q id := by
  have d := ok.depth
  have ne : b.stack ≠ [] := by intro e; simp [e] at d
  refine ⟨⟨d,fun _ => by omega,fun _ => ok.text free⟩,?_⟩
  cases p <;> cases q <;> simp [embed,ne]

end Changes
end Glm53.JSON
