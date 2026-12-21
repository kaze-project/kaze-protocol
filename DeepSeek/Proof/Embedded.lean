import Glimmer.Proof.Object
import Glimmer.Proof.Decode

/-!
Embedding a JSON value into a member preserves its **decoded value**.
The recognizer's wrapping lemma gives the phase at each character. Here
we also relate the two tree builders, including their unfinished numbers,
surrogate pairs, keywords and stacks of arbitrary depth.
-/
namespace DeepSeek.Embedded
open Glimmer (Json)
open Glimmer.Json.Internal Glimmer.JsonText

abbrev Fields := Array (String × Json)

structure Slot where
  fields : Fields
  key : String

namespace Slot

variable {x : Slot} {n : Nat} {a b : Builder}

def frame (x : Slot) : Frame := .object x.fields x.key
def filled (x : Slot) (j : Json) : Frame := .object (x.fields.push (x.key,j)) ""

/-- While reading a value the outer builder has one extra object frame.
For a finished root the result is already in that frame. -/
def Open (x : Slot) (n : Nat) (a b : Builder) : Prop :=
  a.stack.length = n ∧ b.stack = a.stack ++ [x.frame]

def Done (x : Slot) (n : Nat) (a b : Builder) : Prop :=
  match n with
  | 0 => a.stack = [] ∧ b.stack = [x.filled a.result]
  | d+1 => x.Open (d+1) a b

def Empty (a b : Builder) := a.text = "" ∧ b.text = ""
def Waiting (x : Slot) (n : Nat) (a b : Builder) := x.Open n a b ∧ Empty a b
def Active (x : Slot) (n : Nat) (a b : Builder) := x.Open n a b ∧ a.text = b.text

/-- Spare registers can contain data from previous fields. They must
agree only when the decoder can actually use them. -/
def Low : Escape → Prop
  | .lowSlash | .lowU | .hex _ _ true => True
  | _ => False

def Matches (x : Slot) (n : Nat) (p : Phase) (a b : Builder) : Prop :=
  match p with
  | .after => x.Done n a b ∧ Empty a b
  | .str k e => x.Active n a b ∧ (k = true → n ≠ 0) ∧ (Low e → a.high = b.high)
  | .num _ => x.Active n a b
  | .keyword _ => x.Waiting n a b ∧ a.keyword = b.keyword
  | .want => x.Waiting n a b
  | _ => x.Waiting n a b ∧ n ≠ 0

private theorem emitted_text (a : Builder) (v : Json) : (a.emit v).text = a.text := by
  rcases a with ⟨_|⟨_|_,_⟩,_,_,_,_⟩ <;> rfl

theorem Open.emit (h : x.Open n a b) (v : Json) : x.Done n (a.emit v) (b.emit v) := by
  obtain ⟨fs,_,_,_,_⟩ := a
  cases b
  obtain ⟨rfl,rfl⟩ := h
  cases fs with
  | nil => exact ⟨rfl,rfl⟩
  | cons f => cases f <;> exact ⟨rfl,rfl⟩

theorem Open.close (h : x.Open (n+1) a b) (e : Empty a b) :
    Matches x n .after a.close b.close := by
  obtain ⟨fs,r,s,i,k⟩ := a
  obtain ⟨gs,t,u,j,w⟩ := b
  obtain ⟨len,rfl⟩ := h
  cases fs with
  | nil => contradiction
  | cons f fs =>
    have l : fs.length = n := Nat.succ.inj len
    have inner : x.Open n ⟨fs,r,s,i,k⟩ ⟨fs ++ [x.frame],t,u,j,w⟩ := ⟨l,rfl⟩
    have finish (v : Json) : Matches x n .after
        (Builder.emit ⟨fs,r,s,i,k⟩ v) (Builder.emit ⟨fs ++ [x.frame],t,u,j,w⟩ v) :=
      ⟨inner.emit _, by simp only [Empty, emitted_text]; exact e⟩
    cases f with
    | array vs => exact finish (.arr vs)
    | object ps _ => exact finish (.obj ps)

theorem Active.push (h : x.Active n a b) (c : Char) : x.Active n (a.push c) (b.push c) :=
  ⟨h.1, congrArg (·.push c) h.2⟩

theorem Active.number (h : x.Active n a b) : x.Matches n .after a.number b.number := by
  have ready : x.Open n {a with text := ""} {b with text := ""} := h.1
  simp only [Matches, Builder.number, Empty, emitted_text, h.2]
  exact ⟨ready.emit _,trivial,trivial⟩

theorem Active.endString (h : x.Active n a b) (k : Bool) (key : k = true → n ≠ 0) :
    x.Matches n (if k then .colon else .after) (a.endString k) (b.endString k) := by
  cases k with
  | false =>
    have ready : x.Open n {a with text := ""} {b with text := ""} := h.1
    simp only [Matches, Builder.endString, Empty, emitted_text, h.2, Bool.false_eq_true, ↓reduceIte]
    exact ⟨ready.emit _,trivial,trivial⟩
  | true =>
    obtain ⟨fs,r,s,i,l⟩ := a
    cases b
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
    cases fs with
    | nil => exact False.elim (key rfl rfl)
    | cons f =>
      cases f <;> exact ⟨⟨⟨rfl,rfl⟩,rfl,rfl⟩,key rfl⟩

private theorem str (k : Bool) (esc : Escape) (c : Char)
    (h : x.Matches n (.str k esc) a b) (live : inString k esc c ≠ .error) :
    x.Matches n (inString k esc c) (a.char k esc c) (b.char k esc c) := by
  obtain ⟨act,key,high⟩ := h
  cases esc with
  | normal =>
    simp only [inString, Builder.char, beq_iff_eq] at *
    split
    · exact act.endString _ key
    split
    · exact ⟨act,key,False.elim⟩
    split
    · simp_all
    exact ⟨act.push _,key,False.elim⟩
  | slash =>
    simp only [inString, Builder.char, beq_iff_eq] at *
    split
    · exact ⟨act,key,False.elim⟩
    all_goals first | exact ⟨act.push _,key,False.elim⟩ | simp_all
  | lowSlash | lowU =>
    simp only [inString, Builder.char] at *
    split
    · exact ⟨act,key,fun _ => high trivial⟩
    · simp_all
  | hex t v low =>
    cases t with
    | succ t =>
      simp only [inString, Builder.char] at *
      split
      · simp_all
      · exact ⟨act,key,by cases low <;> exact high⟩
    | zero =>
      simp only [inString, Builder.char] at *
      cases hx : hexValue? c with
      | none => rw [hx] at live; contradiction
      | some d =>
        rw [hx] at live
        cases low with
        | true =>
          simp only [Option.getD_some, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte, high trivial] at *
          split
          · exact ⟨act.push _,key,False.elim⟩
          · simp_all
        | false =>
          simp only [Option.getD_some, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte, Bool.false_eq_true] at *
          split
          · exact ⟨act.push _,key,False.elim⟩
          split
          · exact ⟨act,key,fun _ => rfl⟩
          · simp_all

private theorem Waiting.active (h : x.Waiting n a b) : x.Active n a b :=
  ⟨h.1,h.2.1.trans h.2.2.symm⟩

private theorem Waiting.enter (h : x.Waiting n a b) (f : Frame) :
    x.Waiting (n+1) {a with stack := f :: a.stack} {b with stack := f :: b.stack} :=
  ⟨⟨congrArg Nat.succ h.1.1,congrArg (f :: ·) h.1.2⟩,h.2⟩

private theorem opening (s : Cursor) (h : x.Waiting s.stack.length a b) (c : Char)
    (live : (s.openValue c).phase ≠ .error) :
    let t := s.openValue c
    x.Matches t.stack.length t.phase (a.step .want t.phase c) (b.step .want t.phase c) := by
  simp only [Cursor.openValue] at *
  split
  · exact ⟨h.enter _,Nat.succ_ne_zero _⟩
  · exact ⟨h.enter _,Nat.succ_ne_zero _⟩
  · exact ⟨h.active,by simp,False.elim⟩
  · exact ⟨h,rfl⟩
  · exact ⟨h,rfl⟩
  · exact ⟨h,rfl⟩
  · exact h.active.push _
  · exact h.active.push _
  · split
    · simp only [Builder.step, Cursor.mark]
      split <;> first | exact h.active.push _ | contradiction
    · simp_all [Cursor.fail]

private theorem ws_cases {c : Char} (h : Kaze.jsonWhitespace c) :
    c = ' ' ∨ c = '\n' ∨ c = '\r' ∨ c = '\t' := by
  simp [Kaze.jsonWhitespace] at h
  grind

private def sep (a : Builder) (c : Char) : Builder :=
  if c == ']' || c == '}' then a.close else a

private theorem after (s : Cursor) (h : x.Matches s.stack.length .after a b) (c : Char)
    (live : (s.afterValue c).phase ≠ .error) :
    let t := s.afterValue c
    x.Matches t.stack.length t.phase (sep a c) (sep b c) ∧
    a.step .after t.phase c = sep a c ∧ b.step .after t.phase c = sep b c ∧
    (∀ pos, t.phase ≠ .num pos) := by
  simp only [Cursor.afterValue] at *
  split
  · next hw =>
    rcases ws_cases hw with rfl|rfl|rfl|rfl <;> exact ⟨h,rfl,rfl,by simp⟩
  · cases hs : s.stack with
    | nil => simp_all [Cursor.fail]
    | cons head rest =>
      rw [hs] at h
      obtain ⟨ho,he⟩ := h
      have pre : x.Open (rest.length+1) a b := ho
      split
      · next _ eq _ => cases eq; exact ⟨pre.close he,rfl,rfl,by simp⟩
      · next _ eq _ => cases eq; exact ⟨pre.close he,rfl,rfl,by simp⟩
      · exact ⟨⟨pre,he⟩,rfl,rfl,by simp⟩
      · exact ⟨⟨⟨pre,he⟩,Nat.succ_ne_zero _⟩,rfl,rfl,by simp⟩
      · simp_all [Cursor.fail]

private theorem delimiter (s : Cursor) (h : x.Active s.stack.length a b) (c : Char)
    (pos : Numeral) (live : (s.afterValue c).phase ≠ .error) :
    let t := s.afterValue c
    x.Matches t.stack.length t.phase (a.step (.num pos) t.phase c) (b.step (.num pos) t.phase c) := by
  obtain ⟨out,_,_,notNum⟩ := after s h.number c live
  dsimp only
  cases eq : (s.afterValue c).phase <;> rw [eq] at out
  all_goals first | exact out | exact False.elim (notNum _ eq)

private theorem numeral (s : Cursor) (h : x.Active s.stack.length a b) (c : Char)
    (pos : Numeral) (hp : s.phase = .num pos) (live : (s.inNumber pos c).phase ≠ .error) :
    let t := s.inNumber pos c
    x.Matches t.stack.length t.phase (a.step (.num pos) t.phase c) (b.step (.num pos) t.phase c) := by
  simp only [Cursor.inNumber] at *
  repeat' split
  all_goals first
    | exact h.push _
    | (rw [hp]; exact h.push _)
    | (apply delimiter _ h; simp_all)
    | simp_all [Cursor.fail]

private theorem keyword (s : Cursor) (h : x.Waiting s.stack.length a b)
    (same : a.keyword = b.keyword) (p : Char) (cs : List Char) :
    let phase := if cs.isEmpty then Phase.after else Phase.keyword cs
    x.Matches s.stack.length phase (a.step (.keyword (p::cs)) phase p)
      (b.step (.keyword (p::cs)) phase p) := by
  cases cs with
  | nil =>
    change x.Matches _ .after (a.emit a.keyword) (b.emit b.keyword)
    rw [same]
    exact ⟨h.1.emit _,by simp only [Empty,emitted_text]; exact h.2⟩
  | cons => exact ⟨h,same⟩

private theorem nested (h : x.Waiting n a b) (d : n ≠ 0) : x.Matches n .after a b := by
  cases n with
  | zero => contradiction
  | succ => exact ⟨h.1,h.2⟩

theorem step (s : Cursor) (h : x.Matches s.stack.length s.phase a b) (c : Char)
    (live : (s.step c).phase ≠ .error) :
    let t := s.step c
    x.Matches t.stack.length t.phase (a.step s.phase t.phase c) (b.step s.phase t.phase c) := by
  cases hp : s.phase with
  | error => simp [Cursor.step,hp,Cursor.fail] at live
  | str k esc =>
    simp only [Cursor.step,hp] at h live ⊢
    exact str _ _ c h live
  | num pos =>
    simp only [Cursor.step,hp] at h live ⊢
    exact numeral _ h c _ hp live
  | keyword cs =>
    cases cs with
    | nil => simp [Cursor.step,hp,Cursor.fail] at live
    | cons d ds =>
      simp only [Cursor.step,hp] at h live ⊢
      split
      · next e => subst c; exact keyword s h.1 h.2 _ ds
      · simp_all [Cursor.fail]
  | after =>
    simp only [Cursor.step,hp] at h live ⊢
    obtain ⟨out,eqA,eqB,_⟩ := after s h c live
    rw [eqA,eqB]
    exact out
  | want | firstElem | firstKey | key | colon =>
    simp only [Cursor.step,hp] at h live ⊢
    split
    · next hw => rw [hp]; rcases ws_cases hw with rfl|rfl|rfl|rfl <;> exact h
    repeat' split
    all_goals first
      | (apply opening s h; simp_all)
      | (apply opening s h.1; simp_all)
      | (subst c; refine (after s (nested h.1 h.2) _ ?_).1; simp_all)
      | (subst c; exact ⟨h.1.active,fun _ => h.2,False.elim⟩)
      | (subst c; exact h.1)
      | simp_all [Cursor.fail]

end Slot

/-- The two state components from the actual JSON decoder. The position
used in error messages is irrelevant on successfully decoded inputs. -/
structure State where
  scan : Cursor := {}
  tree : Builder := {}

namespace State

def step (s : State) (c : Char) : State :=
  let next := s.scan.step c
  ⟨next,s.tree.step s.scan.phase next.phase c⟩

def read (s : State) (word : String) := word.toList.foldl step s

def value (s : State) : Json :=
  match s.scan.phase with
  | .num _ => s.tree.number.result
  | _ => s.tree.result

theorem read_append (s : State) (u v : String) :
    s.read (u ++ v) = (s.read u).read v := by
  simp [read]

private abbrev InputState := Cursor × Builder × Nat

private def run (xs : List Char) (s : State) (pos : Nat) : Except String Json :=
  (forIn (m := Except String) xs ((s.scan,s.tree,pos) : InputState) (fun c t =>
    let next := t.1.step c
    match next.phase with
    | .error => .error s!"invalid JSON at character {t.2.2}"
    | _ => .ok (.yield (next,t.2.1.step t.1.phase next.phase c,t.2.2+1)))).bind
      fun t =>
        if t.1.finish.isNone then .error "unfinished JSON"
        else match t.1.phase with
          | .num _ => .ok t.2.1.number.result
          | _ => .ok t.2.1.result

private theorem run_cons (xs : List Char) (s : State) (c : Char) (pos : Nat) :
    run (c::xs) s pos =
      if (s.scan.step c).dead then .error s!"invalid JSON at character {pos}"
      else run xs (s.step c) (pos+1) := by
  unfold run
  rw [List.forIn_cons]
  unfold Cursor.dead
  dsimp only [step]
  cases hp : (s.scan.step c).phase <;> rfl

private theorem trace_ok (xs : List Char) (s : State) (pos : Nat) (j : Json)
    (ok : run xs s pos = .ok j) :
    let t := xs.foldl step s
    t.scan.finish.isSome = true ∧ t.value = j := by
  induction xs generalizing s pos with
  | nil =>
    change (if s.scan.finish.isNone then Except.error "unfinished JSON"
      else match s.scan.phase with
        | .num _ => .ok s.tree.number.result
        | _ => .ok s.tree.result) = .ok j at ok
    cases eq : s.scan.finish <;> cases p : s.scan.phase <;> simp_all [value]
  | cons c xs ih =>
    rw [run_cons] at ok
    split at ok
    · contradiction
    exact ih _ _ ok

theorem of_parse (word : String) (j : Json) (ok : Json.parse word = .ok j) :
    let t := read {} word
    t.scan.finish.isSome = true ∧ t.value = j := by
  apply trace_ok word.toList {} 0 _
  have eq : Json.parse word = run word.toList {} 0 := by
    unfold Json.parse
    simp only [String.forIn_eq_forIn_toList]
    rfl
  exact eq.symm.trans ok

theorem scan_fold (s : State) (cs : List Char) :
    (cs.foldl step s).scan = cs.foldl Cursor.step s.scan := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => exact ih (s.step c)

theorem parse_read (word : String) (ok : (read {} word).scan.finish.isSome = true) :
    Json.parse word = .ok (read {} word).value := by
  have h : (classify word).isSome = true := by
    rw [classify, String.foldl_eq_foldl_toList]
    rw [read,scan_fold] at ok
    exact ok
  obtain ⟨j,hj⟩ := (Json.parse_iff _).mpr h
  rw [(of_parse _ _ hj).2,hj]

private theorem wrap_step (s : Cursor) (c : Char) (live : (s.step c).phase ≠ .error) :
    s.wrap.step c = (s.step c).wrap := by
  have eq (t : Cursor) : t.run (String.singleton c) = t.step c := by
    simp [Cursor.run, String.foldl_eq_foldl_toList]
  simpa only [eq] using s.run_wrap (String.singleton c) (by rw [eq]; exact live)

theorem embedded (x : Slot) (cs : List Char) (s : State) (b : Builder)
    (h : x.Matches s.scan.stack.length s.scan.phase s.tree b)
    (live : (cs.foldl step s).scan.phase ≠ .error) :
    let t := cs.foldl step s
    ∃ other, cs.foldl step ⟨s.scan.wrap,b⟩ = ⟨t.scan.wrap,other⟩ ∧
      x.Matches t.scan.stack.length t.scan.phase t.tree other := by
  induction cs generalizing s b with
  | nil => exact ⟨b,rfl,h⟩
  | cons c cs ih =>
    have valid : (s.scan.step c).phase ≠ .error := by
      intro err
      apply live
      rw [scan_fold,List.foldl_cons]
      exact Cursor.error_absorbs _ _ err
    have align : step ⟨s.scan.wrap,b⟩ c =
        ⟨(s.step c).scan.wrap, b.step s.scan.phase (s.scan.step c).phase c⟩ := by
      simp only [step,wrap_step _ _ valid]
      rfl
    rw [List.foldl_cons,List.foldl_cons,align]
    exact ih (s.step c) _ (Slot.step _ h _ valid) live

def AtKey (s : State) (first : Bool) (ps : Fields) : Prop :=
  s.scan = Cursor.keyAt first ∧ s.tree.stack = [.object ps ""] ∧ s.tree.text = ""

def Finished (s : State) (ps : Fields) : Prop :=
  s.scan = Cursor.objectDone ∧ s.tree.result = .obj ps

private theorem emit_member (x : Slot) (a b : Builder) (d : x.Done 0 a b) (blank : Slot.Empty a b) :
    b.stack = [x.filled a.result] ∧ b.text = "" := ⟨d.2,blank.2⟩

private theorem delimit (x : Slot) (s : State) (b : Builder)
    (h : x.Matches s.scan.stack.length s.scan.phase s.tree b)
    (ok : s.scan.finish.isSome = true) :
    let t := mk s.scan.wrap b
    let ps := x.fields.push (x.key,s.value)
    (t.read ", ").AtKey false ps ∧ (t.read "}").Finished ps := by
  obtain ⟨⟨p,cs,k⟩,a⟩ := s
  cases cs with
  | cons => simp [Cursor.finish] at ok
  | nil =>
    simp only at h ok ⊢
    cases p with
    | after =>
      obtain ⟨stack,blank⟩ := emit_member _ _ _ h.1 h.2
      constructor
      · exact ⟨rfl,stack,blank⟩
      · refine ⟨rfl,?_⟩
        change b.close.result = .obj (x.fields.push (x.key,a.result))
        rw [Builder.close,stack]; rfl
    | num pos =>
      have em := Slot.Active.number (x := x) (a := a) (b := b) (n := 0) h
      obtain ⟨stack,blank⟩ := emit_member _ _ _ em.1 em.2
      have done : b.number.close.result = .obj (x.fields.push (x.key,a.number.result)) := by
        rw [Builder.close,stack]; rfl
      cases pos <;> simp [Cursor.finish,Numeral.accept] at ok
      all_goals exact ⟨⟨rfl,stack,blank⟩,rfl,done⟩
    | _ => simp [Cursor.finish] at ok

/-- A member's prefix may follow arbitrary previous members. After a
comma its value has been appended once, and a closing brace instead
produces exactly that same object. -/
theorem read_value (x : Slot) (b : Builder)
    (start : b.stack = [x.frame]) (blank : b.text = "")
    (word : String) (j : Json) (ok : Json.parse word = .ok j) :
    let s := (mk (Cursor.wrap {}) b).read word
    let ps := x.fields.push (x.key,j)
    (s.read ", ").AtKey false ps ∧ (s.read "}").Finished ps := by
  obtain ⟨good,result⟩ := of_parse _ _ ok
  have live : (read {} word).scan.phase ≠ .error := by
    intro eq
    simp [Cursor.finish,eq] at good
  obtain ⟨other,eq,h⟩ := embedded x word.toList {} b ⟨⟨rfl,start⟩,rfl,blank⟩ live
  have out := delimit x (read {} word) other h good
  rw [result] at out
  change (mk (Cursor.wrap {}) b).read word = mk _ _ at eq
  rw [eq]
  exact out

end State
end DeepSeek.Embedded
