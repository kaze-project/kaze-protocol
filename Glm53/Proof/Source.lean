import Glm53.Spec.Source
import Glm53.Proof.Calls

namespace Glm53.Spec.Source

private def Took (xs : Word) (x : Glyph) (r : Production) : Prop :=
  Located r.1.history r.1.stage (xs ++ [x]) ∨
    (r.1.halt ≠ none ∧ Located r.1.history r.1.stage xs)

private theorem failed {h : History} {m : Stage} {xs : Word} {g : Glyph} {f : Fault}
    (w : Located h m xs) : Took xs g (reject h m f) := .inr ⟨by simp [reject], w⟩

private theorem key_start {h xs a ys} (pr : Prior h xs) (op : Open a ys) :
    Located h (.key a "") (xs ++ ys ++ [.tag .key]) := by
  simpa [keyPart,List.append_assoc] using Located.key pr op .empty

private theorem call_end {h xs a ys} (pr : Prior h xs) (op : Open a ys) :
    Located (h.close a) .afterCall (xs ++ ys ++ [.tag .endCall]) :=
  .after (.call pr op) (by simp [History.close])

private theorem take_name (ts : Tools) {h xs s ys} (pr : Prior h xs) (nm : Name s ys)
    (g : Glyph) : Took (xs ++ ys) g (name ts h s g) := by
  cases g with
  | char x =>
    simp only [name]
    split
    · next sep =>
      split
      · next empty =>
        rw [String.isEmpty_iff] at empty
        subst s
        apply Or.inl
        rw [List.append_assoc]
        exact .name pr (.space nm sep)
      · next ne =>
        simp only [named,ne,Bool.false_eq_true,↓reduceIte]
        apply Or.inl
        rw [List.append_assoc]
        exact .args pr (.space (.named nm (mt String.isEmpty_iff.mpr ne)) sep)
    · next letter =>
      split
      · exact failed (.name pr nm)
      · next lt =>
        apply Or.inl
        rw [List.append_assoc]
        exact .name pr (.char nm letter (by simpa using lt))
  | tag t =>
    cases t <;> try exact failed (.name pr nm)
    case key =>
      simp only [name,named]
      split
      · exact failed (.name pr nm)
      · next ne => exact .inl (key_start pr (.named nm (mt String.isEmpty_iff.mpr ne)))
    case endCall =>
      simp only [name,named]
      split
      · exact failed (.name pr nm)
      · next ne => exact .inl (call_end pr (.named nm (mt String.isEmpty_iff.mpr ne)))
  | _ => exact failed (.name pr nm)

private theorem take_args (ts : Tools) {h xs a ys} (pr : Prior h xs) (op : Open a ys)
    (g : Glyph) : Took (xs ++ ys) g (arguments ts h a g) := by
  cases g with
  | char x =>
    simp only [arguments]
    split
    · next sep =>
      apply Or.inl
      rw [List.append_assoc]
      exact .args pr (.space op sep)
    · exact failed (.args pr op)
  | tag t =>
    cases t <;> try exact failed (.args pr op)
    case key => exact .inl (key_start pr op)
    case endCall => exact .inl (call_end pr op)
  | _ => exact failed (.args pr op)

private theorem key_char {h xs a ys k zs} (pr : Prior h xs) (op : Open a ys)
    (lit : Literal .endKey k zs) (x : Char) :
    Took (xs ++ keyPart ys zs) (.char x) (key h a k (.char x)) := by
  apply Or.inl
  simpa [key,next,keyPart,List.append_assoc] using Located.key pr op (.char (x := x) lit)

private theorem key_tag {h xs a ys k zs} (pr : Prior h xs) (op : Open a ys)
    (lit : Literal .endKey k zs) (t : Tag) :
    Took (xs ++ keyPart ys zs) (.tag t) (key h a k (.tag t)) := by
  apply Or.inl
  by_cases e : t = .endKey
  · subst t
    simpa [key,next,header,List.append_assoc] using Located.before pr op lit .empty
  · have w := Located.key pr op (.tag lit e)
    cases t <;> first | contradiction | simpa [key,next,keyPart,List.append_assoc] using w

private theorem before_char (ts : Tools) {h xs a ys k zs sep} (pr : Prior h xs) (op : Open a ys)
    (lit : Literal .endKey k zs) (sp : Spaces sep) (x : Char) :
    Took (xs ++ header ys zs sep) (.char x) (beforeValue ts h a k (.char x)) := by
  simp only [beforeValue]
  split
  · next ok =>
    apply Or.inl
    simpa [header,next,List.append_assoc] using Located.before pr op lit (.add sp ok)
  · exact failed (.before pr op lit sp)

private theorem before_tag (ts : Tools) {h xs a ys k zs sep} (pr : Prior h xs) (op : Open a ys)
    (lit : Literal .endKey k zs) (sp : Spaces sep) (t : Tag) :
    Took (xs ++ header ys zs sep) (.tag t) (beforeValue ts h a k (.tag t)) := by
  cases t <;> try exact failed (.before pr op lit sp)
  apply Or.inl
  simpa [field,beforeValue,parameter,next,List.append_assoc] using Located.value pr op lit sp .empty

private theorem raw_step (ts : Tools) {h xs a ys k zs sep s vs g chunk} (pr : Prior h xs)
    (op : Open a ys) (lit : Literal .endKey k zs) (sp : Spaces sep)
    (v : Literal .endValue s vs) (more : Literal .endValue (s ++ chunk) (vs ++ [g])) :
    Took (xs ++ field ys zs sep vs) g (raw ts h a ⟨k,s⟩ chunk) := by
  have yes : Located h (.value a ⟨k,s ++ chunk⟩) (xs ++ field ys zs sep vs ++ [g]) := by
    simpa [field,List.append_assoc] using Located.value pr op lit sp more
  simp only [raw]
  split
  · exact .inl yes
  · split
    · exact failed (.value pr op lit sp v)
    · exact .inl yes

private theorem value_tag (ts : Tools) {h xs a ys k zs sep s vs} (pr : Prior h xs)
    (op : Open a ys) (lit : Literal .endKey k zs) (sp : Spaces sep)
    (v : Literal .endValue s vs) (t : Tag) :
    Took (xs ++ field ys zs sep vs) (.tag t) (inValue ts h a ⟨k,s⟩ (.tag t)) := by
  by_cases e : t = .endValue
  · subst t
    have yes : Located h (.arguments (a.add ⟨k,s⟩)) (xs ++ field ys zs sep vs ++ [.tag .endValue]) := by
      rw [List.append_assoc]
      exact .args pr (.argument op lit sp v)
    simp only [inValue,fieldEnd]
    split
    · exact .inl yes
    · split
      · exact .inl yes
      · exact failed (.value pr op lit sp v)
  · have q := raw_step ts pr op lit sp v (.tag v e)
    cases t <;> first | contradiction | exact q


private theorem took_char (ts : Tools) {h m xs} (w : Located h m xs) (x : Char) :
    Took xs (.char x) (production ts h m (.char x)) := by
  cases w with
  | body b => exact .inl (.body (.char b))
  | after pr ne =>
    simp only [production,afterCall]
    split
    · next sep => exact .inl (.after (.space pr ne sep) ne)
    · exact failed (.after pr ne)
  | name pr nm => exact take_name ts pr nm _
  | args pr op => exact take_args ts pr op _
  | key pr op lit => exact key_char pr op lit x
  | before pr op lit sp => exact before_char ts pr op lit sp x
  | value pr op lit sp v => exact raw_step ts pr op lit sp v (.char (x := x) v)

private theorem took_tag (ts : Tools) {h m xs} (w : Located h m xs) (t : Tag) :
    Took xs (.tag t) (production ts h m (.tag t)) := by
  cases w with
  | body b =>
    cases t with
    | think => exact .inl (.body (.think b))
    | endThink => exact .inl (.body (.answer b))
    | call => exact .inl (.name (.first b) .start)
    | _ => exact .inl (.body (.tag b (by simp) (by simp) (by simp)))
  | after pr ne =>
    cases t with
    | call => exact .inl (.name pr .start)
    | _ => exact failed (.after pr ne)
  | name pr nm => exact take_name ts pr nm _
  | args pr op => exact take_args ts pr op _
  | key pr op lit => exact key_tag pr op lit t
  | before pr op lit sp => exact before_tag ts pr op lit sp t
  | value pr op lit sp v => exact value_tag ts pr op lit sp v t

private theorem take_one (ts : Tools) {h m xs} (w : Located h m xs) (x : Glyph) :
    Took xs x (read ts ⟨h,m,none⟩ x) := by
  cases x with
  | char c => exact took_char ts w c
  | tag t => exact took_tag ts w t
  | error => exact .inr ⟨by simp [read,reject],w⟩
  | finish => exact .inr ⟨by simp [read],w⟩

theorem covers_step (ts : Tools) (d : Document) {xs : Word} (covered : Covers d xs)
    (g : Glyph) : Covers (read ts d g).1 (xs ++ [g]) := by
  obtain ⟨before,tail,rfl,live,w⟩ := covered
  obtain ⟨h,m,_|e⟩ := d
  · have nil : tail = [] := live rfl
    subst tail
    rw [List.append_nil]
    rcases take_one ts w g with ok|⟨closed,ok⟩
    · exact ⟨_,[],(List.append_nil _).symm,fun _ => rfl,ok⟩
    · exact ⟨_,[g],rfl,fun he => False.elim (closed he),ok⟩
  · have eq : (read ts ⟨h,m,some e⟩ g).1 = ⟨h,m,some e⟩ := by cases g <;> rfl
    rw [eq]
    exact ⟨before,tail ++ [g],List.append_assoc ..,by simp,w⟩

theorem covers_trace (ts : Tools) (d : Document) {xs : Word} (covered : Covers d xs) (ys : Word) :
    Covers (Kaze.Rule.trace (read ts) d ys).1 (xs ++ ys) := by
  induction ys generalizing d xs with
  | nil => simpa using covered
  | cons y ys ih =>
    have q := ih _ (covers_step ts d covered y)
    simpa only [Kaze.Rule.trace,List.append_assoc,List.singleton_append] using q

theorem grammar (ts : Tools) (xs : Word) :
    Covers (Kaze.Rule.trace (read ts) {} xs).1 xs := by
  have w : Covers {} [] := ⟨[],[],rfl,fun _ => rfl,.body .empty⟩
  simpa using covers_trace ts {} w xs

theorem Name.starts {s xs} (h : Name s xs) : ∃ rest, xs = .tag .call :: rest := by
  induction h with
  | start => exact ⟨[],rfl⟩
  | space _ _ ih | char _ _ _ ih => obtain ⟨ys,rfl⟩ := ih; exact ⟨_,rfl⟩

theorem Open.starts {a xs} (h : Open a xs) : ∃ rest, xs = .tag .call :: rest := by
  induction h with
  | named nm _ => exact nm.starts
  | space _ _ ih | argument _ _ _ _ ih => obtain ⟨ys,rfl⟩ := ih; exact ⟨_,rfl⟩

theorem Body.no_calls {ch h xs} (b : Body ch h xs) : h.calls = [] := by
  induction b with
  | empty => rfl
  | think _ ih | answer _ ih => exact ih
  | char _ ih | tag _ _ _ _ ih =>
    simp only [History.append]
    split <;> exact ih

theorem Span.append {xs i a} (w : Span xs i a) (ys : Word) : Span (xs ++ ys) i a := by
  obtain ⟨pre,mid,post,h,rfl,p,l,o⟩ := w
  exact ⟨pre,mid,post ++ ys,h,List.append_assoc ..,p,l,o⟩

theorem Prior.source {h xs} (pr : Prior h xs) {i : Nat} {a : Invocation}
    (pos : h.calls[i]? = some a) : Span xs i a := by
  induction pr with
  | first b => simp [b.no_calls] at pos
  | space _ _ _ ih => exact (ih pos).append _
  | @call h c xs ys pr op ih =>
    by_cases eq : i = h.calls.length
    · subst i
      simp [History.close] at pos
      subst c
      obtain ⟨rest,rfl⟩ := op.starts
      exact ⟨xs,rest,[],h,(List.append_nil _).symm,pr,rfl,op⟩
    · have lt : i < h.calls.length := by
        have bound := (List.getElem?_eq_some_iff.mp pos).choose
        simp [History.close] at bound
        omega
      simp only [History.close, List.getElem?_append_left lt] at pos
      exact ((ih pos).append _).append _

theorem Located.source {h m xs} (w : Located h m xs) {i : Nat} {a : Invocation}
    (pos : h.calls[i]? = some a) : Span xs i a := by
  cases w with
  | body b => simp [b.no_calls] at pos
  | after pr _ => exact pr.source pos
  | name pr _ | args pr _ | key pr _ _ | before pr _ _ _ | value pr _ _ _ _ =>
    exact (pr.source pos).append _

theorem Covers.source {d xs} (w : Covers d xs) {i : Nat} {a : Invocation}
    (pos : d.history.calls[i]? = some a) : Span xs i a := by
  obtain ⟨_,_,rfl,_,loc⟩ := w
  exact (loc.source pos).append _

end Glm53.Spec.Source

namespace Glm53

def Spec.glyphs (v : Vocab) (ids : List TokenId) (e : Option End) :=
  (Kaze.Rule.trace Spec.unicode [] (Spec.expand v ids ++ Spec.ending e)).2

theorem Parser.source_grammar (v : Vocab) (ts : Tools) (xs : List (Array TokenId)) (e : Option End) :
    Spec.Source.Covers (Spec.run v ts (flatten xs) e).document (Spec.glyphs v (flatten xs) e) :=
  Spec.Source.grammar ts _

/-- A real, contiguous GLM invocation in the decoded input, not just a
syntactically valid argument object. No assumption about the suffix. -/
theorem Parser.complete_span (v : Vocab) (ts : Tools) (xs : List (Array TokenId)) (e : Option End)
    {i : Nat} {c : Call} (pos : ((new v ts).collected xs e).output.calls[i]? = some c)
    (done : c.complete = true) :
    ∃ a, Spec.Source.Span (Spec.glyphs v (flatten xs) e) i a ∧
      c.name = a.name ∧ c.arguments = Spec.objectText (schemaOf ts a.name) a.fields := by
  obtain ⟨a,ha,_,hn,_,args,_⟩ := complete_sound v ts xs e pos done
  exact ⟨a,(source_grammar v ts xs e).source ha,hn,args⟩

end Glm53
