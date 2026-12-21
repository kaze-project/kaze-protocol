import Kimi.Event
import Std.Data.HashSet

/-!
The streaming writer retains no value strings. The XTML tag determines
escaping before the first character. For nonstrings it maintains a JSON
cursor instead of buffering the input until the value closes.
-/
namespace Kimi
open Glimmer (Kind)
open Glimmer.JsonText (Cursor)

structure Members where
  keys : Std.HashSet String := {}
  problem : Option Problem := none
  deriving Inhabited

def Members.enter (a : Members) (key : String) (dup : Bool) : Members :=
  ⟨a.keys.insert key, Problem.key a.problem key dup⟩

def Members.check (a : Members) (key : String) (ty : Ty) (actual : Option Kind) : Members :=
  {a with problem := Problem.value a.problem (.field key ty) actual}

inductive Body where
  | fields (acc : Members)
  | field (acc : Members) (key : String) (ty : Ty) (value : Cursor)
  | raw (value : Cursor)
  | afterRaw (problem : Option Problem)
  deriving Inhabited

inductive Writer where
  | between (n : Nat)
  | call (i : Nat) (body : Body)
  deriving Inhabited

namespace Writer

def start := between 0

def closed : Writer → Nat
  | .between n | .call n _ => n

def current : Writer → Option Nat
  | .between _ => none
  | .call n _ => some n

def actual (ty : Ty) (v : Cursor) : Option Kind :=
  if ty == .string then some .string else v.finish

def advance (ty : Ty) (v : Cursor) (s : String) :=
  if ty == .string then v else v.run s

def step (ts : Tools) : Kaze.Rule Writer Item Event
  | w, .text ch s => (w, [.text ch s])
  | .between n, .beginCall name ix =>
    (.call n (.fields {}), [.start n (.make ts name ix)])
  | .between n, .endTools => (.between n, [.seal n])
  | .call i (.fields a), .beginValue (.field k ty) =>
    let dup := a.keys.contains k
    (.call i (.field (a.enter k dup) k ty {}),
      [.beginValue i (.field k ty) a.keys.isEmpty dup])
  | .call i (.fields a), .beginValue .json =>
    if a.keys.isEmpty then (.call i (.raw {}), [.beginValue i .json true false])
    else (.call i (.fields a), [])
  | .call i (.field a k ty v), .data s =>
    (.call i (.field a k ty (advance ty v s)), [.data i (ty == .string) s])
  | .call i (.raw v), .data s =>
    (.call i (.raw (v.run s)), [.data i false s])
  | .call i (.field a k ty v), .endValue =>
    let kind := actual ty v
    (.call i (.fields (a.check k ty kind)), [.endValue i (.field k ty) kind])
  | .call i (.raw v), .endValue =>
    (.call i (.afterRaw (Problem.value none .json v.finish)), [.endValue i .json v.finish])
  | .call i (.fields a), .endCall =>
    (.between (i + 1), [.close i (if a.keys.isEmpty then .empty else .fields) a.problem])
  | .call i (.afterRaw issue), .endCall =>
    (.between (i + 1), [.close i .json issue])
  | w, _ => (w, [])

end Writer
end Kimi
