import Kaze.Stream

namespace Kaze.Rule
variable {S T I O A : Type}

/-- The concrete state represents an abstract residual language.
Every input letter must have exactly the same observable consequences. -/
def Refines (impl : Rule S I O) (spec : Rule T I O) (view : S → T) : Prop :=
  ∀ s x, Prod.map view id (impl s x) = spec (view s) x

@[simp] theorem trace_nil (r : Rule S I O) (s : S) : trace r s [] = (s, []) := rfl

theorem trace_append (r : Rule S I O) (s : S) (xs ys : List I) :
    trace r s (xs ++ ys) =
      let a := trace r s xs
      let b := trace r a.1 ys
      (b.1, a.2 ++ b.2) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp [trace, ih, List.append_assoc]

theorem trace_prefix (r : Rule S I O) (s : S) (xs ys : List I) :
    (trace r s xs).2 <+: (trace r s (xs ++ ys)).2 := by
  rw [trace_append]
  exact List.prefix_append ..

theorem prefix_mono (r : Rule S I O) (s : S) {xs ys : List I}
    (h : xs <+: ys) : (trace r s xs).2 <+: (trace r s ys).2 := by
  obtain ⟨zs, rfl⟩ := h
  exact trace_prefix r s _ _

theorem Refines.trace_eq {impl : Rule S I O} {spec : Rule T I O} {view : S → T}
    (h : Refines impl spec view) (s : S) (xs : List I) :
    Prod.map view id (trace impl s xs) = trace spec (view s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [trace, trace, ← h]
    simp [← ih, Prod.map]

theorem push_eq (r : Rule S I O) (k : Sink A O) (s : S) (a : A) (xs : List I) :
    xs.foldl (push r k) (s, a) =
      let p := trace r s xs
      (p.1, p.2.foldl k a) := by
  induction xs generalizing s a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, trace]
    simp [push, ih]

theorem Refines.fusion {impl : Rule S I O} {spec : Rule T I O} {view : S → T}
    (h : Refines impl spec view) (k : Sink A O) (s : S) (a : A) (xs : List I) :
    Prod.map view id (xs.foldl (push impl k) (s, a)) =
      let p := trace spec (view s) xs
      (p.1, p.2.foldl k a) := by
  rw [push_eq, ← h.trace_eq]
  rfl

end Kaze.Rule
