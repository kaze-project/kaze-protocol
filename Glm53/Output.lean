import Glm53.Types

namespace Glm53

def Call.start (i : Nat) (name : String) (known : Bool) : Call :=
  { index := i, name, registered := known, arguments := "{"
    issues := if known then #[] else #[.unknownTool] }

def Call.add (c : Call) (e : Event) : Call :=
  if c.complete then c
  else
    let next := { c with arguments := c.arguments ++ e.arguments }
    match e with
    | .parameter _ key _ _ extra =>
      { next with preview := some {key}
                  issues := if extra then c.issues.push (.unexpected key) else c.issues }
    | .data _ _ s =>
      { next with preview := c.preview.map fun p => {p with raw := p.raw ++ s} }
    | .endParameter _ key _ _ mismatch =>
      { next with preview := none
                  issues := if mismatch then c.issues.push (.typeMismatch key) else c.issues }
    | .duplicate _ key => { next with issues := c.issues.push (.duplicate key) }
    | .close _ missing =>
      { next with complete := true, issues := c.issues ++ (missing.map Issue.missing).toArray }
    | _ => next

def Output.add (o : Output) (e : Event) : Output :=
  match e with
  | .text .reasoning s => { o with reasoning := o.reasoning ++ s }
  | .text .content s => { o with content := o.content ++ s }
  | .call i name known => { o with calls := o.calls.push (Call.start i name known) }
  | .parameter i .. | .commitString i .. | .data i .. | .endParameter i ..
  | .duplicate i .. | .close i .. =>
    { o with calls := o.calls.modify i (·.add e) }

def Output.consume (o : Output) (es : Array Event) := es.foldl add o

/-- A lightweight alternative when a client already tracks call metadata.
Append only deltas for the requested zero-based call index. -/
def Event.appendArguments (i : Nat) (acc : String) (e : Event) : String :=
  if e.index? == some i then acc ++ e.arguments else acc

def Output.argumentsAt (o : Output) (i : Nat) : String :=
  (o.calls[i]?.map (·.arguments)).getD ""

/-- Coalesce adjacent runs within one feed. Neither control events nor
field boundaries can move. No packet is retained across feeds. -/
inductive Run where
  | text (ch : Channel)
  | data (i : Nat) (d : Delivery)
  deriving Inhabited, DecidableEq

def Run.event (r : Run) (s : String) : Event :=
  match r with
  | .text ch => .text ch s
  | .data i d => .data i d s

structure Batch where
  events : Array Event := #[]
  pending : Option (Run × String) := none
  deriving Inhabited

namespace Batch

def flush (b : Batch) : Array Event :=
  match b.pending with
  | none => b.events
  | some (r, s) => b.events.push (r.event s)

def extend (b : Batch) (r : Run) (s : String) : Batch :=
  match b.pending with
  | some (p, t) =>
    if p = r then { b with pending := some (r, t ++ s) }
    else ⟨b.events.push (p.event t), some (r, s)⟩
  | none => { b with pending := some (r, s) }

def add (b : Batch) : Event → Batch
  | .text ch s => b.extend (.text ch) s
  | .data i d s => b.extend (.data i d) s
  | e => ⟨b.flush.push e, none⟩

end Batch
end Glm53
