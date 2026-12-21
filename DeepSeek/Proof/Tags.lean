import DeepSeek.Proof.Spans
import DeepSeek.Spec.Template

namespace DeepSeek.Spec.Template
open Grammar

private theorem strip_head (xs ys : List Char) : strip xs (xs ++ ys) = some ys := by
  simp [strip, List.isPrefixOf_iff_prefix]

theorem named_label (u : Use) (h : u.name ≠ "") : named u.label = some u.name := by
  have eq : u.label.toList = invokePrefix.toList ++ (u.name.toList ++ ['"']) := by
    simp only [Use.label, String.toList_append, List.append_assoc]
    rfl
  simp [named, eq, strip_head, h, guard]

theorem field_label (a : Argument) : field a.label =
    some (a.key, if a.string then .string else .json) := by
  have eq : a.label.toList = parameterPrefix.toList ++
      (a.key.toList ++ (if a.string then stringTail.toList else jsonTail.toList)) := by
    cases b : a.string <;> simp only [Argument.label, b, Bool.false_eq_true, ↓reduceIte,
      String.toList_append, List.append_assoc] <;> rfl
  have diff (xs : List Char) : strip stringTail.toList.reverse (jsonTail.toList.reverse ++ xs) = none := rfl
  cases b : a.string <;> simp [field, eq, b, strip_head, diff]

private theorem interior_quote (s : String) : interior (s ++ "\"") = false := by
  have q : "\"".toList = ['"'] := rfl
  simp [interior, String.back_eq, String.back?_eq, q]

private theorem no_gt_label (u : Use) (h : u.Valid) : '>' ∉ u.label.toList := by
  simp [Use.label, h.safeName]

private theorem no_gt_field (a : Argument) (h : a.Valid) : '>' ∉ a.label.toList := by
  cases hf : a.string <;> simp [Argument.label, hf, h.1]

private theorem body_step (ts : Tools) (d : Document) (e : Expect) (b : Bool) (s : String)
    (c : Char) (h : c ≠ '>') :
    runWord ts (.tag e (.body b s), d) [.char c] =
      (.tag e (.body b (s.push c)), d) := by
  simp [runWord, play, Kaze.Rule.trace, read, tag, h, production]

private theorem body_chars (ts : Tools) (d : Document) (e : Expect) (b : Bool) (s : String)
    (xs : List Char) (h : '>' ∉ xs) :
    runWord ts (.tag e (.body b s), d) (xs.map Atom.char) =
      (.tag e (.body b (s ++ String.ofList xs)), d) := by
  induction xs generalizing s with
  | nil => simp
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.map_cons, ← List.singleton_append, runWord_append, body_step _ _ _ _ _ _ (Ne.symm h.1),
      ih _ h.2, String.ofList_cons, ← String.append_assoc, String.append_singleton]

private theorem open_label (ts : Tools) (d : Document) (e : Expect) (s : String)
    (h : '>' ∉ s.toList) (q : interior s = false) :
    runWord ts (.tag e .gap, d) (opening s) =
      let out := production e (.body false s) (closeTag e false s)
      (out.1, (Kaze.Rule.trace (emit ts) d out.2).1) := by
  rw [opening, runWord_append, runWord_append]
  have init : runWord ts (.tag e .gap, d) [.char '<', .marker .dsml] =
      (.tag e (.body false ""), d) := rfl
  rw [init, letters, body_chars _ _ _ _ _ _ h, String.empty_append, String.ofList_toList]
  simp [runWord, play, Kaze.Rule.trace, read, tag, q]

theorem invoke_open (ts : Tools) (r t : String) (xs : List Invocation) (n : Nat)
    (e : Expect) (he : e = .firstInvoke ∨ e = .nextInvoke) (u : Use) (hu : u.Valid) :
    runWord ts (.tag e .gap, ⟨r,t,xs,.gap,n⟩) (opening u.label) =
      (.tag .parameter .gap, ⟨r,t,xs,.call ⟨u.name,[]⟩,n⟩) := by
  rw [open_label _ _ _ _ (no_gt_label u hu) (interior_quote _)]
  rcases he with rfl|rfl <;> simp [closeTag, named_label u hu.nonempty, production,
    Kaze.Rule.trace, emit]

theorem parameter_open (ts : Tools) (r t : String) (xs : List Invocation) (n : Nat)
    (inv : Invocation) (a : Argument) (ha : a.Valid) :
    runWord ts (.tag .parameter .gap, ⟨r,t,xs,.call inv,n⟩) (opening a.label) =
      (.history .value [], ⟨r,t,xs,.value inv ⟨a.key, a.toParameter.flag, ""⟩,n⟩) := by
  have q : interior a.label = false := by
    have ends : ∃ s, a.label = s ++ "\"" := by
      cases f : a.string
      · refine ⟨" parameter name=\"" ++ a.key ++ "\" string=\"false", ?_⟩
        simp only [Argument.label, f, String.append_assoc] <;> rfl
      · refine ⟨" parameter name=\"" ++ a.key ++ "\" string=\"true", ?_⟩
        simp only [Argument.label, f, String.append_assoc] <;> rfl
    obtain ⟨s,e⟩ := ends
    rw [e, interior_quote]
  rw [open_label _ _ _ _ (no_gt_field a ha) q]
  simp [closeTag, field_label, production, Kaze.Rule.trace, emit, Argument.toParameter]

theorem line_feed (ts : Tools) (d : Document) (e : Expect) :
    runWord ts (.tag e .gap, d) lf = (.tag e .gap, d) := rfl

theorem invoke_close (ts : Tools) (r t : String) (xs : List Invocation) (n : Nat)
    (inv : Invocation) :
    runWord ts (.tag .parameter .gap, ⟨r,t,xs,.call inv,n⟩) (closing " invoke") =
      (.tag .nextInvoke .gap, ⟨r,t,xs ++ [inv],.gap,n⟩) := rfl

theorem calls_close (ts : Tools) (r t : String) (xs : List Invocation) :
    runWord ts (.tag .nextInvoke .gap, ⟨r,t,xs,.gap,0⟩) (closing " calls") =
      (.afterBlock, ⟨r,t,xs,.gap,xs.length⟩) := by
  change (Scan.afterBlock, Document.mk r t xs .gap (max 0 xs.length)) = _
  rw [Nat.max_eq_right (Nat.zero_le _)]

end DeepSeek.Spec.Template
