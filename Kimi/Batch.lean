import Kimi.Event

namespace Kimi

/-- Only consecutive fragments in one channel or one value may coalesce. -/
inductive Run where
  | text (ch : Channel)
  | data (index : Nat) (quoted : Bool)
  deriving Inhabited, DecidableEq

def Run.event (r : Run) (s : String) : Event :=
  match r with
  | .text ch => .text ch s
  | .data i b => .data i b s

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
    if p = r then {b with pending := some (r, t ++ s)}
    else ⟨b.events.push (p.event t), some (r, s)⟩
  | none => {b with pending := some (r, s)}

def add (b : Batch) : Event → Batch
  | .text ch s => b.extend (.text ch) s
  | .data i quoted s => b.extend (.data i quoted) s
  | e => ⟨b.flush.push e, none⟩

end Batch
end Kimi
