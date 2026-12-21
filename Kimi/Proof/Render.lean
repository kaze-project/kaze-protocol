import Kimi.Proof.Structure
import Kimi.Proof.Attribute
import Kimi.Spec.Template

namespace Kimi.Spec
open Kaze.Rule (trace trace_append)

def Reads (s : Scan) (xs : List Octet) (t : Scan) (ys : List Item) : Prop :=
  ∃ ps, trace utf8 [] xs = ([], ps) ∧ trace read s ps = (t, ys)

abbrev At (z : Zone) := Scan.content z []

namespace Reads

theorem nil (s : Scan) : Reads s [] s [] := ⟨[], rfl, rfl⟩

theorem append {s t u : Scan} {xs ys : List Octet} {a b : List Item}
    (x : Reads s xs t a) (y : Reads t ys u b) : Reads s (xs ++ ys) u (a ++ b) := by
  obtain ⟨ps, hx, ex⟩ := x
  obtain ⟨qs, hy, ey⟩ := y
  refine ⟨ps ++ qs, ?_, ?_⟩
  · rw [trace_append, hx]; simp [hy]
  · rw [trace_append, ex]; simp [ey]

private theorem header_text (z : Zone) (h : List Char) (m : Mark) (cs acc : List Char) :
    trace read (.delimiter z h m acc) (cs.map fun c => Part.text (String.singleton c)) =
      (.delimiter z h m (acc ++ cs), []) := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih => simp [trace, read, ih, List.append_assoc]

theorem tag (z : Zone) (held : List Char) (m : Mark) (s : String)
    (dest : Zone) (out : List Item) (live : z ≠ .messageClosed)
    (h : Grammar.tag z (String.ofList held) m s = some (dest, out)) :
    Reads (.content z held) (marker m s) (At dest) out := by
  have first : read (.content z held) (.ctrl (.tag m)) = (.delimiter z held m [], []) := by
    cases z <;> first | contradiction | rfl
  refine ⟨.ctrl (.tag m) :: (letters s ++ [.ctrl .sep]), ?_, ?_⟩
  · unfold marker
    simp only [trace_append, trace, utf8, decode_string]
    rfl
  · rw [trace, first]
    simp only [List.nil_append, trace_append, letters, header_text, trace, read,
      interpret, List.append_nil, String.ofList_toList, h]

theorem openTag (z : Zone) (s : String) (dest : Zone) (out : List Item)
    (live : z ≠ .messageClosed)
    (h : Grammar.tag z "" .opening s = some (dest, out)) :
    Reads (At z) (opening s) (At dest) out := tag z [] .opening s dest out live h

theorem closeTag (z : Zone) (s : String) (dest : Zone) (out : List Item)
    (live : z ≠ .messageClosed)
    (h : Grammar.tag z "" .closing s = some (dest, out)) :
    Reads (At z) (closing s) (At dest) out := tag z [] .closing s dest out live h

private theorem data_span (z : Zone) (cs : List Char) (ok : z = .argument ∨ z = .json) :
    trace read (At z) (cs.map fun c => Part.text (String.singleton c)) =
      (At z, cs.map fun c => Item.data (String.singleton c)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have e : read (At z) (.text (String.singleton c)) = (At z, [.data (String.singleton c)]) :=
      by rcases ok with rfl|rfl <;> rfl
    simp only [List.map_cons, trace, e, ih]
    rfl

theorem data (z : Zone) (s : String) (ok : z = .argument ∨ z = .json) :
    Reads (At z) (bytes s) (At z) (dataChars s) :=
  ⟨_, decode_string s, data_span z s.toList ok⟩

theorem field (f : Field) (form : Form) (h : form = .empty ∨ form = .fields) :
    Reads (At (.call form)) f.render (At (.call .fields)) f.items := by
  have hf : fieldHeader f.key f.ty ≠ "json type=\"object\"" := by
    intro eq
    have e := congrArg (fun x => x.toList.head?) eq
    change some 'a' = some 'j' at e
    contradiction
  have first : Reads (At (.call form)) (opening (fieldHeader f.key f.ty)) (At .argument)
      [.beginValue (.field f.key f.ty)] := by
    apply openTag _ _ _ _ (by simp)
    rcases h with rfl | rfl <;> simp [Grammar.tag, Grammar.nextField, field_ok, hf]
  have last := closeTag .argument "argument" (.call .fields) [.endValue] (by simp) rfl
  exact (first.append (data _ f.raw (.inl rfl))).append last

theorem fields (fs : List Field) (form : Form) (h : form = .empty ∨ form = .fields) :
    Reads (At (.call form)) (fs.flatMap Field.render)
      (At (.call (if fs.isEmpty then form else .fields))) (fs.flatMap Field.items) := by
  induction fs generalizing form with
  | nil => exact nil _
  | cons f fs ih =>
    have more := ih .fields (.inr rfl)
    simp only [ite_self] at more
    exact (field f form h).append more

def resulting : Args → Form
  | .fields fs => if fs.isEmpty then .empty else .fields
  | .raw _ => .json

theorem args (a : Args) :
    Reads (At (.call .empty)) a.render (At (.call (resulting a))) a.items := by
  cases a with
  | fields fs => exact fields fs _ (.inl rfl)
  | raw s =>
    have first := openTag (.call .empty) "json type=\"object\"" .json
      [.beginValue .json] (by simp) rfl
    have last := closeTag .json "json" (.call .json) [.endValue] (by simp) rfl
    exact (first.append (data _ s (.inr rfl))).append last

theorem request (c : Request) (i : Nat) (hasCall : Bool) (h : c.name ≠ "") :
    Reads (At (.tools hasCall)) (c.render i) (At (.tools true))
      (invocation ⟨c.name, some (toString (i+1)), c.arguments⟩) := by
  have first : Reads (At (.tools hasCall)) (opening (callHeader c.name (toString (i+1))))
      (At (.call .empty)) [.beginCall c.name (some (toString (i+1)))] := by
    apply openTag _ _ _ _ (by simp)
    simp [Grammar.tag, call_ok _ _ h]
  have last := closeTag (.call (resulting c.arguments)) "call" (.tools true) [.endCall]
    (by simp) (by cases resulting c.arguments <;> rfl)
  exact (first.append (args c.arguments)).append last

theorem calls (i : Nat) (b : Bool) (cs : List Request) (h : ∀ c ∈ cs, c.name ≠ "") :
    Reads (At (.tools b)) (requests i cs) (At (.tools (if cs.isEmpty then b else true)))
      ((numbered i cs).flatMap invocation) := by
  induction cs generalizing i b with
  | nil => exact nil _
  | cons c cs ih =>
    have more := ih (i+1) true (fun x hx => h x (by simp [hx]))
    simp only [ite_self] at more
    exact (request c i b (h c (by simp))).append more

def toolItems (cs : List Request) :=
  (numbered 0 cs).flatMap invocation ++ if cs.isEmpty then [] else [.endTools]

theorem tools (cs : List Request) (h : ∀ c ∈ cs, c.name ≠ "") :
    Reads (At .afterResponse) (toolsSection cs ++ closing "message")
      (At .messageClosed) (toolItems cs) := by
  cases cs with
  | nil => exact closeTag .afterResponse "message" .messageClosed [] (by simp) rfl
  | cons c cs =>
    have first := openTag .afterResponse "tools" (.tools false) [] (by simp) rfl
    have last := closeTag (.tools true) "tools" .afterTools [.endTools] (by simp) rfl
    have msg := closeTag .afterTools "message" .messageClosed [] (by simp) rfl
    have e := ((first.append (calls 0 false (c :: cs) h)).append last).append msg
    simpa [toolsSection, toolItems] using e

end Reads
end Kimi.Spec
