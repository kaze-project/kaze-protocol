import Kimi.Proof.Channels

/-! Publishing the interpreted template restores the original argument
lists in occurrence order, as well as both text projections. -/
namespace Kimi.Spec
open Kaze.Rule (trace trace_append)

def Gives (ts : Tools) (l : Ledger) (xs : List Item) (u : Ledger)
    (reasoning content : String) : Prop :=
  (trace (emit ts) l xs).1 = u ∧ projection .reasoning xs = reasoning ∧
    projection .response xs = content

namespace Gives
variable {ts : Tools}

theorem append {a b c : Ledger} {xs ys : List Item} {r s t u : String}
    (x : Gives ts a xs b r s) (y : Gives ts b ys c t u) :
    Gives ts a (xs ++ ys) c (r ++ t) (s ++ u) := by
  simp only [Gives, trace_append, x.1, y.1, projection_append, x.2.1, x.2.2, y.2.1, y.2.2, and_self]

theorem join {a b c : Ledger} {xs ys : List Item}
    (x : Gives ts a xs b "" "") (y : Gives ts b ys c "" "") :
    Gives ts a (xs ++ ys) c "" "" := by simpa using x.append y

theorem nil (l : Ledger) : Gives ts l [] l "" "" := ⟨rfl, rfl, rfl⟩

theorem action {x : Item} {a b : Ledger}
    (he : (emit ts a x).1 = b) (no : ∀ ch s, x ≠ .text ch s) :
    Gives ts a [x] b "" "" := by
  refine ⟨he, ?_, ?_⟩ <;> cases x <;> first | rfl | exact False.elim (no _ _ rfl)

private theorem word (l : Ledger) (ch : Channel) (s : String) (grouped : Bool) :
    Gives ts l (speech ch s grouped) l
      (if ch = .reasoning then s else "") (if ch = .response then s else "") := by
  cases grouped with
  | true =>
    by_cases h : s = ""
    · subst s; cases ch <;> exact nil _
    · cases ch <;> simp [Gives, speech, Grammar.release, h, trace, emit, projection]
  | false =>
    have expand (cs : List Char) :
        Gives ts l (cs.map fun c => Item.text ch (String.singleton c)) l
          (if ch = .reasoning then String.ofList cs else "")
          (if ch = .response then String.ofList cs else "") := by
      induction cs with
      | nil => simp [Gives, projection]
      | cons c cs ih =>
        have first : Gives ts l [.text ch (String.singleton c)] l
            (if ch = .reasoning then String.singleton c else "")
            (if ch = .response then String.singleton c else "") := by
          cases ch <;> simp [Gives, trace, emit, projection]
        cases ch <;> simpa [String.ofList_cons] using first.append ih
    simpa [speech, spoken] using expand s.toList

theorem lines (l : Ledger) (a : Assistant) (style : Style) :
    Gives ts l (a.lines style) l (a.reasoning.getD "") a.content := by
  let pending := match style with | .unknownPrefill => true | _ => false
  cases h : a.reasoning with
  | none =>
    simp only [Assistant.lines, h, Option.getD_none]
    exact word l .response a.content pending
  | some s =>
    have h1 := word (ts := ts) l .reasoning s pending
    have h2 := word (ts := ts) l .response a.content false
    cases style <;> simpa [Assistant.lines, h, pending, speech] using h1.append h2

private def active (p : List (Invocation Args)) (n : String) (ix : Option String)
    (d : Draft) : Ledger := {past := p, active := some ⟨n, ix, d⟩}

private theorem data (p : List (Invocation Args)) (n : String) (ix : Option String)
    (f : String → Draft)
    (advance : ∀ a b, (emit ts (active p n ix (f a)) (.data b)).1 =
      active p n ix (f (a ++ b))) (s : String) :
    Gives ts (active p n ix (f "")) (dataChars s) (active p n ix (f s)) "" "" := by
  have aux (cs : List Char) (a : String) :
      Gives ts (active p n ix (f a)) (cs.map fun c => Item.data (String.singleton c))
        (active p n ix (f (a ++ String.ofList cs))) "" "" := by
    induction cs generalizing a with
    | nil => simp; exact nil _
    | cons c cs ih =>
      have first := action (advance a (String.singleton c)) (by simp)
      simpa [String.ofList_cons, String.push_eq_append, -String.append_singleton, String.append_assoc]
        using first.join (ih _)
  simpa [dataChars] using aux s.toList ""

private theorem field (p : List (Invocation Args)) (n : String) (ix : Option String)
    (fs : List Field) (f : Field) :
    Gives ts (active p n ix (.fields fs)) f.items (active p n ix (.fields (fs ++ [f]))) "" "" := by
  have first : Gives ts (active p n ix (.fields fs)) [.beginValue (.field f.key f.ty)]
      (active p n ix (.field fs f.key f.ty "")) "" "" := ⟨rfl, rfl, rfl⟩
  have body := data (ts := ts) p n ix (.field fs f.key f.ty) (fun _ _ => rfl) f.raw
  have last : Gives ts (active p n ix (.field fs f.key f.ty f.raw)) [.endValue]
      (active p n ix (.fields (fs ++ [f]))) "" "" := ⟨rfl, rfl, rfl⟩
  exact (first.join body).join last

private theorem fields (p : List (Invocation Args)) (n : String) (ix : Option String)
    (acc fs : List Field) :
    Gives ts (active p n ix (.fields acc)) (fs.flatMap Field.items)
      (active p n ix (.fields (acc ++ fs))) "" "" := by
  induction fs generalizing acc with
  | nil => simp; exact nil _
  | cons f fs ih =>
    have h := field (ts := ts) p n ix acc f
    simpa [List.append_assoc] using h.join (ih _)

private theorem invoke (p : List (Invocation Args)) (c : Invocation Args) :
    Gives ts {past := p} (invocation c) {past := p ++ [c]} "" "" := by
  obtain ⟨n, ix, args⟩ := c
  have first : Gives ts {past := p} [.beginCall n ix]
      (active p n ix (.fields [])) "" "" := ⟨rfl, rfl, rfl⟩
  cases args with
  | fields fs =>
    have last : Gives ts (active p n ix (.fields fs)) [.endCall]
        {past := p ++ [⟨n, ix, .fields fs⟩]} "" "" := ⟨rfl, rfl, rfl⟩
    exact (first.join (fields _ _ _ [] fs)).join last
  | raw s =>
    have beginRaw : Gives ts (active p n ix (.fields [])) [.beginValue .json]
        (active p n ix (.raw "")) "" "" := ⟨rfl, rfl, rfl⟩
    have body := data (ts := ts) p n ix Draft.raw (fun _ _ => rfl) s
    have last : Gives ts (active p n ix (.raw s)) [.endValue, .endCall]
        {past := p ++ [⟨n, ix, .raw s⟩]} "" "" := ⟨rfl, rfl, rfl⟩
    simpa [invocation, Args.items, List.append_assoc] using
      ((first.join beginRaw).join body).join last

theorem calls (p cs : List (Invocation Args)) :
    Gives ts {past := p} (cs.flatMap invocation) {past := p ++ cs} "" "" := by
  induction cs generalizing p with
  | nil => simp; exact nil _
  | cons c cs ih =>
    simpa [List.append_assoc] using (invoke p c).join (ih _)

end Gives

@[simp] theorem numbered_length (i : Nat) (cs : List Request) :
    (numbered i cs).length = cs.length := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih => simp [numbered, ih]

theorem Gives.tools (ts : Tools) (cs : List Request) :
    Gives ts {} (Reads.toolItems cs)
      {past := numbered 0 cs, sealedCount := cs.length} "" "" := by
  cases cs with
  | nil => exact Gives.nil _
  | cons c cs =>
    let p := numbered 0 (c :: cs)
    have last : Gives ts {past := p} [.endTools] {past := p, sealedCount := (c :: cs).length}
        "" "" := by
      refine Gives.action ?_ (by simp)
      simp [emit, p]
    exact (Gives.calls [] p).join last

theorem Gives.message (ts : Tools) (a : Assistant) (style : Style) :
    Gives ts {} (a.lines style ++ Reads.toolItems a.calls)
      {past := numbered 0 a.calls, sealedCount := a.calls.length}
      (a.reasoning.getD "") a.content := by
  simpa using (Gives.lines {} a style).append (Gives.tools ts a.calls)

end Kimi.Spec
