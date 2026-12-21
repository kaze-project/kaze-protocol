import Glm53.Proof.Streaming

/-! Project the published event stream to tool starts and ends. This gives
a direct specification of when an event-only consumer may seal each call. -/
namespace Glm53

inductive Boundary where
  | start (index : Nat) (name : String) (registered : Bool)
  | close (index : Nat)
  deriving Repr, DecidableEq

def Event.boundaries : Event → List Boundary
  | .call i name known => [.start i name known]
  | .close i _ => [.close i]
  | _ => []

@[simp] theorem Event.boundaries_atoms (e : Event) :
    e.atoms.flatMap boundaries = e.boundaries := by
  cases e <;> simp [atoms,boundaries,List.flatMap_map]

theorem Event.boundaries_log (es : List Event) :
    (es.flatMap atoms).flatMap boundaries = es.flatMap boundaries := by
  induction es with
  | nil => rfl
  | cons x xs ih => simp [ih]

namespace Spec

/-- Each entry in the raw list of completed invocations contributes
exactly one start and one close, in order. At most one open name follows. -/
def History.boundaries (ts : Tools) (h : History) : List Boundary :=
  (h.calls.mapIdx fun i c => [Boundary.start i c.name (registered ts c.name),.close i]).flatten

def starts (ts : Tools) (n : Nat) : Stage → List Boundary
  | .arguments c | .key c _ | .beforeValue c _ | .value c _ =>
    [.start n c.name (registered ts c.name)]
  | _ => []

def Document.boundaries (ts : Tools) (d : Document) : List Boundary :=
  d.history.boundaries ts ++ starts ts d.history.calls.length d.stage

@[simp] theorem History.boundaries_close (ts : Tools) (h : History) (c : Invocation) :
    (h.close c).boundaries ts = h.boundaries ts ++
      [.start h.calls.length c.name (registered ts c.name),.close h.calls.length] := by
  simp [History.close,History.boundaries,List.mapIdx_append]

def Tracks (ts : Tools) (h : History) (m : Stage) (r : Production) : Prop :=
  r.1.boundaries ts = (Document.mk h m none).boundaries ts ++ r.2.flatMap Event.boundaries

private theorem named_tracks (ts : Tools) (h : History) (s : String) (f : Follow) :
    Tracks ts h (.name s) (named ts h s f) := by
  unfold named
  split
  · simp [Tracks,reject,Document.boundaries]
  · cases f <;>
      simp [Tracks,Document.boundaries,starts,next,close,Event.boundaries]

private theorem raw_tracks (ts : Tools) (h : History) (c : Invocation) (f : Argument) (s : String) :
    Tracks ts h (.value c f) (raw ts h c f s) := by
  simp only [raw,dataLabels]
  repeat' split
  all_goals simp [Tracks,Document.boundaries,starts,next,reject,Event.boundaries]

private theorem end_tracks (ts : Tools) (h : History) (c : Invocation) (f : Argument) :
    Tracks ts h (.value c f) (fieldEnd ts h c f) := by
  simp only [fieldEnd]
  repeat' split
  all_goals simp [Tracks,Document.boundaries,starts,next,reject,Event.boundaries,endLabel,Invocation.add]

private theorem parameter_tracks (ts : Tools) (h : History) (c : Invocation) (key : String) :
    Tracks ts h (.beforeValue c key) (parameter ts h c key) := by
  simp only [parameter]
  split <;> simp [Tracks,Document.boundaries,starts,next,Event.boundaries]

private theorem close_tracks (ts : Tools) (h : History) (c : Invocation) :
    Tracks ts h (.arguments c) (close ts h c) := by
  simp [Tracks,close,Document.boundaries,starts,next,Event.boundaries]

private theorem char_tracks (ts : Tools) (h : History) (m : Stage) (x : Char) :
    Tracks ts h m (production ts h m (.char x)) := by
  cases m with
  | body ch =>
    cases ch <;> simp [Tracks,production,body,say,next,Document.boundaries,starts,
      History.append,History.boundaries,Event.boundaries]
  | value c f => exact raw_tracks ..
  | key => simp [Tracks,production,key,Document.boundaries,starts,next]
  | name s =>
    simp only [production,name]
    repeat' split
    all_goals try simp only [named_tracks]
    all_goals simp [Tracks,Document.boundaries,starts,next,reject]
  | _ =>
    simp only [production,arguments,beforeValue,afterCall]
    split <;> simp [Tracks,Document.boundaries,starts,next,reject]

private theorem tag_tracks (ts : Tools) (h : History) (m : Stage) (t : Tag) :
    Tracks ts h m (production ts h m (.tag t)) := by
  cases m with
  | body ch =>
    cases ch <;> cases t <;> simp [Tracks,production,body,say,next,Document.boundaries,starts,
      History.append,History.boundaries,Event.boundaries]
  | value c f => cases t <;> simp only [production,inValue,end_tracks,raw_tracks]
  | beforeValue c k =>
    cases t <;> simp only [production,beforeValue,parameter_tracks]
    all_goals simp [Tracks,Document.boundaries,reject]
  | arguments c =>
    cases t <;> simp only [production,arguments,close_tracks]
    all_goals simp [Tracks,Document.boundaries,starts,next,reject]
  | name s =>
    cases t <;> simp only [production,name,named_tracks]
    all_goals simp [Tracks,Document.boundaries,reject]
  | _ => cases t <;> simp [Tracks,production,key,afterCall,Document.boundaries,starts,next,reject]

theorem read_tracks (ts : Tools) (d : Document) (x : Glyph) :
    (read ts d x).1.boundaries ts = d.boundaries ts ++ (read ts d x).2.flatMap Event.boundaries := by
  obtain ⟨h,m,_|e⟩ := d
  · cases x with
    | char => exact char_tracks ..
    | tag => exact tag_tracks ..
    | _ => simp [read,reject,Document.boundaries]
  · cases x <;> simp [read]

theorem trace_tracks (ts : Tools) (d : Document) (xs : List Glyph) :
    let q := Kaze.Rule.trace (read ts) d xs
    q.1.boundaries ts = d.boundaries ts ++ q.2.flatMap Event.boundaries := by
  induction xs generalizing d with
  | nil => simp [Kaze.Rule.trace]
  | cons x xs ih =>
    simp only [Kaze.Rule.trace,ih,read_tracks,List.flatMap_append,List.append_assoc]

end Spec

theorem Parser.lifecycle (v : Vocab) (ts : Tools) (xs : List (Array TokenId)) (e : Option End) :
    ((new v ts).deliver xs e).2.toList.flatMap Event.boundaries =
      (Spec.run v ts (flatten xs) e).document.boundaries ts := by
  rw [← Event.boundaries_log,(deliver_correct v ts xs e).2.1,Event.boundaries_log]
  exact (Spec.trace_tracks ts {} (Kaze.Rule.trace Spec.unicode []
    (Spec.expand v (flatten xs) ++ Spec.ending e)).2).symm

end Glm53
