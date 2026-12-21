import DeepSeek.Event

namespace DeepSeek

/-- Adjacent text on one channel, or raw data within one field, may be
coalesced inside a single feed. No structural events are coalesced. -/
inductive Run where
  | text (ch : Channel)
  | data (i : Nat) (enc : Encoding)
  deriving Inhabited, DecidableEq

def Run.event (r : Run) (s : String) : Event :=
  match r with
  | .text ch => .text ch s
  | .data i enc => .data i enc s

/-- Observers may ignore the division of a run into transport packets. -/
def Compatible (k : Kaze.Sink A Event) : Prop :=
  ∀ a r s t, k (k a (Run.event r s)) (r.event t) = k a (r.event (s ++ t))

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
  | .data i enc s => b.extend (.data i enc) s
  | e => ⟨b.flush.push e, none⟩

end Batch
end DeepSeek
