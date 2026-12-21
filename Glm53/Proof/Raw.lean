import Glm53.Proof.Clean

/-! The raw argument view is available without waiting for a JSON type.
This observer forgets JSON punctuation, delivery modes and catch-up events.
It retains field boundaries, duplicate notices and every payload scalar. -/
namespace Glm53

inductive FieldPiece where
  | start (i : Nat) (k : String)
  | char (i : Nat) (x : Char)
  | stop (i : Nat) (k : String)
  | duplicate (i : Nat) (k : String)
  deriving Repr, DecidableEq

def Event.pieces : Event → List FieldPiece
  | .parameter i k .. => [.start i k]
  | .data i _ s => s.toList.map (FieldPiece.char i)
  | .endParameter i k .. => [.stop i k]
  | .duplicate i k => [.duplicate i k]
  | _ => []

@[simp] theorem Event.pieces_atoms (e : Event) : e.atoms.flatMap pieces = e.pieces := by
  cases e <;> simp [atoms,pieces,List.flatMap_map]
  case data i _ s => induction s.toList <;> simp_all

theorem Event.pieces_log (es : List Event) :
    (es.flatMap atoms).flatMap pieces = es.flatMap pieces := by
  induction es with
  | nil => rfl
  | cons x xs ih => simp [ih]

namespace Spec

def Argument.pieces (i : Nat) (seen : List String) (f : Argument) (done : Bool) : List FieldPiece :=
  if seen.contains f.key then [.duplicate i f.key]
  else [.start i f.key] ++ f.raw.toList.map (FieldPiece.char i) ++
    (if done then [.stop i f.key] else [])

def fields (i : Nat) (seen : List String) : List Argument → List FieldPiece
  | [] => []
  | f :: rest => f.pieces i seen true ++ fields i (seen ++ [f.key]) rest

def Invocation.pieces (i : Nat) (a : Invocation) := Spec.fields i [] a.fields

def History.pieces (h : History) :=
  (h.calls.mapIdx fun i a => a.pieces i).flatten

def stagePieces (i : Nat) : Stage → List FieldPiece
  | .arguments c | .key c _ | .beforeValue c _ => c.pieces i
  | .value c f => c.pieces i ++ f.pieces i (c.fields.map Argument.key) false
  | _ => []

def Document.pieces (d : Document) :=
  d.history.pieces ++ stagePieces d.history.calls.length d.stage

private theorem more_fields (i : Nat) (seen : List String) (fs : List Argument) (f : Argument) :
    fields i seen (fs ++ [f]) =
      fields i seen fs ++ f.pieces i (seen ++ fs.map Argument.key) true := by
  induction fs generalizing seen with
  | nil => simp [fields]
  | cons x xs ih => simp [fields,ih]

@[simp] theorem Invocation.pieces_add (i : Nat) (c : Invocation) (f : Argument) :
    (c.add f).pieces i = c.pieces i ++ f.pieces i (c.fields.map Argument.key) true := by
  simp [pieces,add,more_fields]

@[simp] theorem History.pieces_close (h : History) (c : Invocation) :
    (h.close c).pieces = h.pieces ++ c.pieces h.calls.length := by
  simp [History.pieces,History.close,List.mapIdx_append]

private theorem keys (ts : Tools) (c : Invocation) (k : String) :
    k ∈ (c.summary ts).keys ↔ k ∈ c.fields.map Argument.key := by
  simp [Invocation.summary,Summary.keys_spec,Summary.initial]

def Shows (h : History) (m : Stage) (r : Production) : Prop :=
  r.1.pieces = (Document.mk h m none).pieces ++ r.2.flatMap Event.pieces

private theorem named_shows (ts : Tools) (h : History) (s : String) (f : Follow) :
    Shows h (.name s) (named ts h s f) := by
  unfold named
  split
  · simp [Shows,reject,Document.pieces]
  · cases f <;> simp [Shows,Document.pieces,stagePieces,next,close,Event.pieces,
      Invocation.pieces,fields]

private theorem labels (n : Nat) (p : Property) (raw s : String) :
    (dataLabels n p raw s).flatMap Event.pieces = s.toList.map (FieldPiece.char n) := by
  unfold dataLabels
  repeat' split
  all_goals simp [Event.pieces]

private theorem raw_shows (ts : Tools) (h : History) (c : Invocation) (f : Argument) (s : String) :
    Shows h (.value c f) (raw ts h c f s) := by
  simp [raw,keys,-List.mem_map]
  repeat' split
  all_goals simp_all [-List.mem_map,Shows,Document.pieces,stagePieces,Argument.pieces,next,reject,
    Argument.push,labels]

private theorem end_shows (ts : Tools) (h : History) (c : Invocation) (f : Argument) :
    Shows h (.value c f) (fieldEnd ts h c f) := by
  simp [fieldEnd,keys,-List.mem_map]
  repeat' split
  all_goals simp_all [-List.mem_map,Shows,Document.pieces,stagePieces,Argument.pieces,next,reject,
    Event.pieces,endLabel]

private theorem parameter_shows (ts : Tools) (h : History) (c : Invocation) (k : String) :
    Shows h (.beforeValue c k) (parameter ts h c k) := by
  simp [parameter,keys,-List.mem_map]
  split <;> simp_all [-List.mem_map,Shows,Document.pieces,stagePieces,next,Argument.pieces,Event.pieces]

private theorem close_shows (ts : Tools) (h : History) (c : Invocation) :
    Shows h (.arguments c) (close ts h c) := by
  simp [Shows,close,Document.pieces,stagePieces,next,Event.pieces]

private theorem char_shows (ts : Tools) (h : History) (m : Stage) (x : Char) :
    Shows h m (production ts h m (.char x)) := by
  cases m with
  | body ch =>
    cases ch <;> simp [Shows,production,body,say,next,Document.pieces,stagePieces,
      History.append,History.pieces,Event.pieces]
  | value c f => exact raw_shows ..
  | key => simp [Shows,production,key,Document.pieces,stagePieces,next]
  | name s =>
    simp only [production,name]
    repeat' split
    all_goals try simp only [named_shows]
    all_goals simp [Shows,Document.pieces,stagePieces,next,reject]
  | _ =>
    simp only [production,arguments,beforeValue,afterCall]
    split <;> simp [Shows,Document.pieces,stagePieces,next,reject]

private theorem tag_shows (ts : Tools) (h : History) (m : Stage) (t : Tag) :
    Shows h m (production ts h m (.tag t)) := by
  cases m with
  | body ch =>
    cases ch <;> cases t <;> simp [Shows,production,body,say,next,Document.pieces,stagePieces,
      History.append,History.pieces,Event.pieces]
  | value c f => cases t <;> simp only [production,inValue,end_shows,raw_shows]
  | beforeValue c k =>
    cases t <;> simp only [production,beforeValue,parameter_shows]
    all_goals simp [Shows,Document.pieces,reject]
  | arguments c =>
    cases t <;> simp only [production,arguments,close_shows]
    all_goals simp [Shows,Document.pieces,stagePieces,next,reject]
  | name s =>
    cases t <;> simp only [production,name,named_shows]
    all_goals simp [Shows,Document.pieces,reject]
  | _ => cases t <;> simp [Shows,production,key,afterCall,Document.pieces,stagePieces,next,reject]

theorem read_shows (ts : Tools) (d : Document) (x : Glyph) :
    (read ts d x).1.pieces = d.pieces ++ (read ts d x).2.flatMap Event.pieces := by
  obtain ⟨h,m,_|e⟩ := d
  · cases x with
    | char => exact char_shows ..
    | tag => exact tag_shows ..
    | _ => simp [read,reject,Document.pieces]
  · cases x <;> simp [read]

theorem trace_shows (ts : Tools) (d : Document) (xs : List Glyph) :
    let q := Kaze.Rule.trace (read ts) d xs
    q.1.pieces = d.pieces ++ q.2.flatMap Event.pieces := by
  induction xs generalizing d with
  | nil => simp [Kaze.Rule.trace]
  | cons x xs ih =>
    simp only [Kaze.Rule.trace,ih,read_shows,List.flatMap_append,List.append_assoc]

end Spec

theorem Parser.raw_delivery (v : Vocab) (ts : Tools) (xs : List (Array TokenId)) (e : Option End) :
    ((new v ts).deliver xs e).2.toList.flatMap Event.pieces =
      (Spec.run v ts (flatten xs) e).document.pieces := by
  rw [← Event.pieces_log,(deliver_correct v ts xs e).2.1,Event.pieces_log]
  exact (Spec.trace_shows ts {} (Kaze.Rule.trace Spec.unicode []
    (Spec.expand v (flatten xs) ++ Spec.ending e)).2).symm

end Glm53
