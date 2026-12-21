import Glimmer.Proof.Frames
import Glimmer.Proof.Termination

namespace Glimmer.Spec
open Kaze

private theorem no_text (k : View) (ps : List Parameter) :
    k.collect (ps.flatMap Parameter.items) = "" := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have z : k.collect (p.pieces.map Item.data) = "" := by
      generalize p.pieces = pieces
      induction pieces <;> simp_all [View.piece]
    simp [View.collect_append, ih, Parameter.items, View.piece, z]

theorem Frame.view {m : Message} {xs : List Item} (h : Frame m xs) (k : View) :
    k.collect xs = m.view k := by
  cases h with
  | text _ ok => exact ok _
  | tool n ps =>
    simp [Message.view, View.collect_append, invocation, no_text, View.piece]

theorem Frames.views {ms : List Message} {xs : List Item} (h : Frames ms xs) (k : View) :
    k.collect xs = String.join (ms.map (Message.view k)) := by
  induction h with
  | nil => simp [String.join_nil]
  | cons step _ ih => rw [View.collect_append, step.view, ih, List.map_cons, String.join_cons]

private def out (ts : Tools) (xs : List Item) := (written ts xs).2.foldl Output.add {}

private theorem more (ts : Tools) (xs ys : List Item) :
    (out ts xs).Stable (out ts (xs ++ ys)) :=
  Output.Stable.of_prefix {} (Rule.trace_prefix (emit ts) writerStart xs ys)

/-- A certificate for a whole number of messages at the start of a turn. -/
private structure Presented (ts : Tools) (xs : List Item) (cs : List (CallInfo × String)) : Prop where
  state : ∃ r, (written ts xs).1 = .between cs.length r
  confirmed : cs.length ≤ (out ts xs).sealedCount
  calls : ∀ (i : Nat) (x : CallInfo × String), cs[i]? = some x →
    ∃ c : Call, (out ts xs).calls[i]? = some c ∧ c.complete = true ∧ (c.info, c.arguments) = x

namespace Presented
variable {ts : Tools} {xs : List Item} {cs : List (CallInfo × String)}

private theorem nil (ts : Tools) : Presented ts [] [] := by
  refine ⟨⟨"",rfl⟩,Nat.le_refl _,?_⟩
  simp

private theorem text (s : Presented ts xs cs) (ys : List Item) (ht : TextOnly ys) :
    Presented ts (xs ++ ys) cs := by
  have stable := more ts xs ys
  refine ⟨?_,Nat.le_trans s.confirmed stable.seals,?_⟩
  · obtain ⟨r,w⟩ := s.state
    refine ⟨r,?_⟩
    unfold written at *
    simp only [Rule.trace_append, w]
    clear stable
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      obtain ⟨ch,m,rfl⟩ := ht a (.head _)
      exact ih (fun b hb => ht b (.tail _ hb))
  · intro i x hx
    obtain ⟨c,pos,done,desc⟩ := s.calls i x hx
    exact ⟨c,stable.frozen pos done,done,desc⟩

private theorem tool (s : Presented ts xs cs) (n : String) (ps : List Parameter) :
    let t := Tools.describe ts n n
    let expected := (t, rawObject (schemaOf ts t.name) (rawFields ps))
    Presented ts (xs ++ ([.tool n] ++ invocation n ps ++ [.endBlock])) (cs ++ [expected]) := by
  let t := Tools.describe ts n n
  let ys := xs ++ [.tool n]
  let zs := ys ++ invocation n ps
  obtain ⟨r,w⟩ := s.state
  have routed : (written ts ys).1 = .between cs.length n := by
    unfold written ys at *
    rw [Rule.trace_append]
    simp [w, Rule.trace, emit]
  obtain ⟨stop,c,pos,done,name,args⟩ := after_invoke_exact ts ys cs.length n n ps routed
  have after : written ts (zs ++ [.endBlock]) =
      (.between (cs.length + 1) n, (written ts zs).2 ++ [.seal (cs.length + 1)]) := by
    unfold written zs at *
    rw [Rule.trace_append]
    simp only [stop, Rule.trace, emit, List.append_nil]
  rw [← List.append_assoc, ← List.append_assoc]
  refine ⟨⟨n, ?_⟩, ?_, ?_⟩
  · rw [List.length_append, List.length_singleton]
    exact congrArg Prod.fst after
  · change (cs ++ [_]).length ≤ (out ts (zs ++ [.endBlock])).sealedCount
    simp [out, after, Output.add]
    exact Nat.le_max_right ..
  · intro i x hx
    by_cases hi : i < cs.length
    · rw [List.getElem?_append_left hi] at hx
      obtain ⟨a,atI,d,desc⟩ := s.calls i x hx
      have stable := ((more ts xs [.tool n]).trans (more ts ys (invocation n ps))).trans
        (more ts zs [.endBlock])
      exact ⟨a,stable.frozen atI d,d,desc⟩
    · rw [List.getElem?_append_right (by omega)] at hx
      have k : i = cs.length := by
        obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hx
        simp only [List.length_singleton] at lt
        omega
      subst i
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hx
      refine ⟨c,(more ts zs [.endBlock]).frozen pos done,done,?_⟩
      rw [← hx, args, name, rawObject_eq]

private theorem frames (s : Presented ts xs cs) {ms : List Message} {ys : List Item}
    (h : Frames ms ys) :
    Presented ts (xs ++ ys) (cs ++ ms.filterMap (Message.call ts)) := by
  induction h generalizing xs cs with
  | nil => simpa using s
  | cons f _ ih =>
    rw [← List.append_assoc]
    cases f with
    | text h _ => exact ih (s.text _ h)
    | tool n ps =>
      have y := ih (s.tool n ps)
      simpa only [List.append_assoc, List.singleton_append, List.filterMap_cons, Message.call] using y

end Presented

private theorem framed (ts : Tools) (ms : List Message) (e : Option End) (wire : List Octet)
    (h : Frames ms (Rule.trace read start (Rule.trace utf8 [] wire).2).2)
    (ended : let s := (derive ts wire).status
      s.terminal = e.isSome ∧ s.reason = e ∧ s.fault = none ∧ s.heldChars = 0 ∧ s.heldBytes = 0) :
    Published ts ms e (derive ts wire).result := by
  let xs := (Rule.trace read start (Rule.trace utf8 [] wire).2).2
  let d := derive ts wire
  let calls := ms.filterMap (Message.call ts)
  have p : Presented ts xs calls := by
    simpa using (Presented.nil ts).frames h
  obtain ⟨recip,w⟩ := p.state
  have ledger := word_calls ts xs
  dsimp only at ledger
  rw [w] at ledger
  have n : (out ts xs).calls.size = calls.length := ledger.size
  have hseal : (out ts xs).sealedCount = calls.length := Nat.le_antisymm ledger.seals p.confirmed
  have output : d.result.output = out ts xs := rfl
  have status : d.status.closed = calls.length ∧ d.status.current = none := by
    change d.writer = .between calls.length recip at w
    unfold Derivation.status
    rw [w]
    cases d.scan <;> exact ⟨rfl,rfl⟩
  obtain ⟨terminal,reason,fault,hc,hb⟩ := ended
  change Published ts ms e d.result
  refine ⟨?_,n,?_,?_,?_,status.2,terminal,reason,fault,hc,hb⟩
  · intro k
    rw [show d = derive ts wire from rfl, projected]
    exact h.views k
  · exact status.1.trans n.symm
  · exact hseal.trans n.symm
  · intro i pair hi
    obtain ⟨c,pos,done,desc⟩ := p.calls i pair hi
    rw [output]
    refine ⟨c,pos,(ledger.index i c pos).1,done,?_,desc⟩
    rw [Output.blockClosed, hseal, decide_eq_true_eq]
    exact (ledger.index i c pos).2.mp done

theorem template (ts : Tools) (ms : List Message) (r : End)
    (ne : ms ≠ []) (valid : ∀ m ∈ ms, m.valid) :
    RoundTrip ts ms r (derive ts (Message.render r ms true)).result := by
  obtain ⟨ch,xs,readOk,h⟩ := read_frames ms true r ne valid
  change Rule.trace read start (Rule.trace utf8 [] (Message.render r ms true)).2 =
    (.done {zone := .body ch, reason := some r}, xs) at readOk
  apply framed
  · rw [readOk]; exact h
  · simp [Derivation.status, derive, readOk]

theorem template_eom (ts : Tools) (ms : List Message) (e : Option End)
    (valid : ∀ m ∈ ms, m.valid) :
    Published ts ms e (derive ts (Message.renderPrefix ms true ++ terminate e)).result := by
  obtain ⟨xs,b,u,h⟩ := read_eom_frames ms true valid
  change Rule.trace read start (Rule.trace utf8 [] (Message.renderPrefix ms true)).2 =
    (Message.startAt (true && ms.isEmpty), xs) at u
  apply framed
  · cases e <;>
      simp only [terminate, Rule.trace_append, b, u, Rule.trace, utf8, List.append_nil]
    · exact h
    · have no (flag : Bool) (r : End) :
          (read (Message.startAt flag) (.ctrl (.finish r))).2 = [] := by cases flag <;> rfl
      rw [no, List.append_nil]; exact h
  · cases e <;>
      simp only [derive, Derivation.status, terminate, Rule.trace_append, b, u,
        Rule.trace, utf8, List.append_nil]
    all_goals cases ms <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Glimmer.Spec

namespace Glimmer.Parser

/-- Positive end-to-end law for arbitrary nonempty lists of template messages.
It allows any subdivision into BPE tokens and any partition of those tokens.
There is no limit on the number of text segments, calls, or parameters. -/
theorem template_roundtrip (v : Vocab) (ts : Tools) (chunks : List (Array TokenId))
    (end? : Option End) (ms : List Spec.Message) (r : End)
    (ne : ms ≠ []) (valid : ∀ m ∈ ms, m.valid)
    (wire : Spec.expand v (flatten chunks) ++ Spec.terminate end? = Spec.Message.render r ms true) :
    Spec.RoundTrip ts ms r ((new v ts).collected chunks end?) := by
  rw [collected_correct, Spec.run, wire]
  exact Spec.template ts ms r ne valid

/-- On any segment boundary the preceding messages, including every complete
call, are available immediately. The caller may continue or finalize. -/
theorem template_eom (v : Vocab) (ts : Tools) (chunks : List (Array TokenId))
    (e : Option End) (ms : List Spec.Message)
    (valid : ∀ m ∈ ms, m.valid)
    (wire : Spec.expand v (flatten chunks) = Spec.Message.renderPrefix ms true) :
    Spec.Published ts ms e ((new v ts).collected chunks e) := by
  rw [collected_correct, Spec.run, wire]
  exact Spec.template_eom ts ms e valid

/-- A control ID already ended the template turn, so later input is inert. -/
theorem template_terminated (v : Vocab) (ts : Tools) (chunks tail : List (Array TokenId))
    (end? : Option End) (ms : List Spec.Message) (r : End)
    (ne : ms ≠ []) (valid : ∀ m ∈ ms, m.valid)
    (wire : Spec.expand v (flatten chunks) = Spec.Message.render r ms true) :
    Spec.RoundTrip ts ms r ((new v ts).collected (chunks ++ tail) end?) := by
  have a := template_roundtrip v ts chunks none ms r ne valid (by simpa [Spec.terminate] using wire)
  rw [after_terminal _ _ _ _ a.terminal]
  exact a

end Glimmer.Parser

namespace Glimmer

/-- Batch round trip, whether the serving engine retained or removed the
final control ID. In the latter case, supply the actual stop reason. -/
theorem parse_template (v : Vocab) (ts : Tools) (ids : Array TokenId)
    (ms : List Spec.Message) (r reason : End) (ne : ms ≠ []) (valid : ∀ m ∈ ms, m.valid)
    (wire : Spec.expand v ids.toList = Spec.Message.render r ms true ∨
      Spec.expand v ids.toList ++ Spec.terminate (some reason) = Spec.Message.render r ms true) :
    Spec.RoundTrip ts ms r (parse v ts ids reason) := by
  rcases wire with retained|removed
  · have a := Parser.template_terminated v ts [ids] [] (some reason) ms r ne valid
      (by simpa [Parser.flatten] using retained)
    simpa [Parser.stream_eq_parse, Parser.flatten] using a
  · rw [parse_correct, Spec.run, removed]
    exact Spec.template ts ms r ne valid

end Glimmer
