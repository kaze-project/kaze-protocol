import Glm53.Proof.Payload

namespace Glm53.Template
open Spec (History Document Invocation Stage)

private def position (s : String) (fs : List Spec.Argument) : Stage :=
  match fs with
  | [] => .name s
  | _ :: _ => .arguments ⟨s,fs⟩

private theorem begin_key (ts : Tools) (h : History) (s : String) (nonempty : s ≠ "")
    (ps : List Spec.Argument) :
    scan ts ⟨h,position s ps,none⟩ [.tag .key] = ⟨h,.key ⟨s,ps⟩ "",none⟩ := by
  cases ps with
  | nil =>
    simp [position,scan,Atom.glyph,Kaze.Rule.trace,Spec.read,Spec.production,Spec.name,
      Spec.named,nonempty,Spec.next]
  | cons => rfl

private theorem field (ts : Tools) (h : History) (s : String) (nonempty : s ≠ "")
    (ps : List Spec.Argument) (p : Field) (ok : p.Safe (schemaOf ts s)) :
    scan ts ⟨h,position s ps,none⟩ p.render =
      ⟨h,position s (ps ++ [p.argument]),none⟩ := by
  rw [Field.render,scan_append,scan_append,scan_append,scan_append,
    begin_key _ _ _ nonempty, key_text _ _ _ _ _ ok.1, String.empty_append]
  let a : Invocation := ⟨s,ps⟩
  let k := spelling p.key
  have openValue : scan ts ⟨h,.key a k,none⟩ [.tag .endKey,.tag .value] =
      ⟨h,.value a ⟨k,""⟩,none⟩ := rfl
  have good : Spec.valid (Property.get (schemaOf ts a.name) k) (spelling p.raw) = true := ok.2.2
  rw [openValue, value_text _ _ _ _ _ _ ok.2.1 (by rw [String.empty_append]; exact good),
    String.empty_append]
  have pos : position s (ps ++ [p.argument]) = .arguments (a.add p.argument) := by cases ps <;> rfl
  rw [pos]
  change (Spec.fieldEnd ts h a ⟨k,spelling p.raw⟩).1 = _
  simp only [Spec.fieldEnd,good,↓reduceIte]
  split <;> rfl

private theorem fields (ts : Tools) (h : History) (s : String) (nonempty : s ≠ "")
    (ps : List Spec.Argument) (fs : List Field) (ok : ∀ p ∈ fs, p.Safe (schemaOf ts s)) :
    scan ts ⟨h,position s ps,none⟩ (fs.flatMap Field.render) =
      ⟨h,position s (ps ++ fs.map Field.argument),none⟩ := by
  induction fs generalizing ps with
  | nil => simp
  | cons p fs ih =>
    simp only [List.forall_mem_cons] at ok
    rw [List.flatMap_cons,scan_append,field _ _ _ nonempty _ _ ok.1,ih _ ok.2,
      List.append_assoc,List.singleton_append,List.map_cons]

private theorem close (ts : Tools) (h : History) (s : String) (nonempty : s ≠ "")
    (ps : List Spec.Argument) :
    scan ts ⟨h,position s ps,none⟩ [.tag .endCall] =
      ⟨h.close ⟨s,ps⟩,.afterCall,none⟩ := by
  cases ps with
  | nil =>
    simp [position,scan,Atom.glyph,Kaze.Rule.trace,Spec.read,Spec.production,Spec.name,
      Spec.named,nonempty,Spec.next,Spec.close]
  | cons => rfl

/-- Proof for a whole call, including the no-argument production. -/
theorem invocation (ts : Tools) (h : History) (m : Stage)
    (start : m = .afterCall ∨ ∃ ch, m = .body ch)
    (c : Call) (safe : c.Safe ts) :
    scan ts ⟨h,m,none⟩ c.render = ⟨h.close c.invocation,.afterCall,none⟩ := by
  have entry : scan ts ⟨h,m,none⟩ [.tag .call] = ⟨h,.name "",none⟩ := by
    rcases start with rfl|⟨_,rfl⟩ <;> rfl
  rw [Call.render,scan_append,scan_append,scan_append,entry,plain,name_text _ _ _ _ safe.letters,
    String.ofList_toList,String.empty_append]
  rw [show Mode.name c.name = position c.name [] from rfl, fields _ _ _ safe.nonempty _ _ safe.fields,
    List.nil_append,close _ _ _ safe.nonempty]
  rfl

theorem calls (ts : Tools) (h : History) (m : Stage)
    (start : m = .afterCall ∨ ∃ ch, m = .body ch)
    (cs : List Call) (ok : ∀ c ∈ cs, c.Safe ts) :
    scan ts ⟨h,m,none⟩ (cs.flatMap Call.render) =
      ⟨{h with calls := h.calls ++ cs.map Call.invocation},
       if cs.isEmpty then m else .afterCall, none⟩ := by
  induction cs generalizing h m with
  | nil => simp
  | cons c cs ih =>
    simp only [List.forall_mem_cons] at ok
    rw [List.flatMap_cons,scan_append,invocation _ _ _ start c ok.1,
      ih _ _ (.inl rfl) ok.2]
    simp [History.close,List.append_assoc]

def ready (t : Turn) : Document :=
  ⟨t.history, if t.calls.isEmpty then .body .content else .afterCall,none⟩

theorem render_turn (ts : Tools) (t : Turn) (safe : t.Safe ts) :
    scan ts {} t.render = ready t := by
  rw [Turn.render,scan_append,scan_append,scan_append,body_text _ _ _ _ safe.privateText]
  have endThink (h : History) :
      scan ts ⟨h,.body .reasoning,none⟩ [.tag .endThink] = ⟨h,.body .content,none⟩ := rfl
  rw [endThink,body_text _ _ _ _ safe.publicText,calls _ _ _ (.inr ⟨_,rfl⟩) _ safe.tools]
  simp [ready,Turn.history,History.append]

theorem render_implicit (ts : Tools) (t : Turn) (safe : t.Safe ts)
    (empty : t.content = []) (nonempty : t.calls ≠ []) :
    scan ts {} t.implicitRender = ready t := by
  rw [Turn.implicitRender,scan_append,body_text _ _ _ _ safe.privateText,
    calls _ _ _ (.inr ⟨_,rfl⟩) _ safe.tools]
  simp [ready,Turn.history,History.append,empty,nonempty]

end Glm53.Template
