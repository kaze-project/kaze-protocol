import DeepSeek.Proof.Checks

namespace DeepSeek

/-- Independently of provenance, a successful lookup returns exactly
the object decoded from this slot's actual accumulated argument string. -/
theorem Call.object_iff (c : Call) (x : Json) :
    c.object? = some x ↔ c.complete = true ∧
      Glimmer.Json.parse c.arguments = .ok x ∧ ∃ fields, x = .obj fields := by
  cases hp : Glimmer.Json.parse c.arguments with
  | error => simp [object?,hp]
  | ok j =>
    cases j <;> cases hc : c.complete <;> simp [object?,hp,hc]
    all_goals rintro rfl <;> simp

theorem Result.candidate?_iff (r : Result) (i : Nat) (info : CallInfo) (x : Json) :
    r.candidate? i = some (info,x) ↔ r.candidate i = true ∧
      ∃ c, r.output.calls[i]? = some c ∧ c.info = info ∧ c.object? = some x := by
  cases h : r.candidate i <;> cases hs : r.output.calls[i]? <;> simp [candidate?, h, hs]
  exact and_comm

namespace Parser
variable (v : Vocab) (ts : Tools) (m : Mode) (chunks : List (Array TokenId)) (e : Option End)

theorem object_available (i : Nat) (c : Call)
    (found : ((new v ts m).collected chunks e).output.calls[i]? = some c) :
    c.object?.isSome = true ↔ c.complete = true := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨x,h⟩
    exact ((c.object_iff x).mp h).1
  · intro ok
    obtain ⟨fields,h⟩ := complete_decodes v ts m chunks e i c found ok
    exact ⟨.obj fields,(c.object_iff _).mpr ⟨ok,h,_,rfl⟩⟩

theorem candidate_available (i : Nat) :
    let r := (new v ts m).collected chunks e
    (r.candidate? i).isSome = true ↔ r.candidate i = true := by
  let r := (new v ts m).collected chunks e
  change (r.candidate? i).isSome = true ↔ r.candidate i = true
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨info,x⟩,h⟩
    exact ((r.candidate?_iff i info x).mp h).1
  · intro ok
    obtain ⟨c,fields,h,clean,decoded⟩ := candidate_decodes v ts m chunks e i ok
    have complete := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp clean).1).1
    have obj := (c.object_iff _).mpr ⟨complete,decoded,_,rfl⟩
    exact ⟨_,(r.candidate?_iff i _ _).mpr ⟨ok,c,h,rfl,obj⟩⟩

end Parser
end DeepSeek
