import Kimi.Proof.Render

namespace Kimi.Spec
open Kaze.Rule (trace trace_append)

def spoken (ch : Channel) (s : String) :=
  s.toList.map (fun c => Item.text ch (String.singleton c))

/-- Inside a known channel each character is available immediately.
An unknown first channel waits for exactly one resolving tag. -/
def speech (ch : Channel) (s : String) (pending : Bool) :=
  if pending then Grammar.release ch s else spoken ch s

def Assistant.lines (a : Assistant) (style : Style) : List Item :=
  let pending := match style with | .unknownPrefill => true | _ => false
  match a.reasoning with
  | none => speech .response a.content pending
  | some s => speech .reasoning s pending ++ spoken .response a.content

namespace Reads

private theorem say (z dest : Zone) (ch : Channel) (s : String)
    (ok : ∀ x, read (At z) (.text x) = (At dest, [.text ch x]))
    (more : ∀ x, read (At dest) (.text x) = (At dest, [.text ch x]))
    (ne : z = dest ∨ s ≠ "") :
    Reads (At z) (bytes s) (At dest) (spoken ch s) := by
  refine ⟨_, decode_string s, ?_⟩
  simp only [letters, spoken]
  have h : z = dest ∨ s.toList ≠ [] := by simpa using ne
  clear ne
  generalize s.toList = cs at h ⊢
  induction cs generalizing z with
  | nil => have hz : z = dest := by simpa using h
           subst z; rfl
  | cons c cs ih =>
    simp only [List.map_cons, trace, ok, ih dest more (.inl rfl)]
    rfl

theorem think (s : String) :
    Reads (At .think) (bytes s ++ closing "think") (At .afterThink)
      (spoken .reasoning s) := by
  have chars := say .think .think .reasoning s (fun _ => rfl) (fun _ => rfl) (.inl rfl)
  simpa using chars.append (closeTag .think "think" .afterThink [] (by simp) rfl)

theorem response (s : String) :
    Reads (At .response) (bytes s ++ closing "response") (At .afterResponse)
      (spoken .response s) := by
  have chars := say .response .response .response s (fun _ => rfl) (fun _ => rfl) (.inl rfl)
  simpa using chars.append (closeTag .response "response" .afterResponse [] (by simp) rfl)

theorem think_prefix (s : String) :
    Reads (At (.start .thinking)) (bytes s ++ closing "think") (At .afterThink)
      (spoken .reasoning s) := by
  by_cases e : s = ""
  · subst s
    exact closeTag (.start .thinking) "think" .afterThink [] (by simp) rfl
  · have chars := say (.start .thinking) .prefilledThink .reasoning s
      (fun _ => rfl) (fun _ => rfl) (.inr e)
    simpa using chars.append (closeTag .prefilledThink "think" .afterThink [] (by simp) rfl)

theorem response_prefix (s : String) :
    Reads (At (.start .response)) (bytes s ++ closing "response") (At .afterResponse)
      (spoken .response s) := by
  by_cases e : s = ""
  · subst s
    exact closeTag (.start .response) "response" .afterResponse [] (by simp) rfl
  · have chars := say (.start .response) .response .response s
      (fun _ => rfl) (fun _ => rfl) (.inr e)
    simpa using chars.append (closeTag .response "response" .afterResponse [] (by simp) rfl)

theorem undecided (s : String) :
    Reads (At (.start .auto)) (bytes s) (.content (.start .auto) s.toList) [] := by
  refine ⟨_, decode_string s, ?_⟩
  suffices ∀ (cs held : List Char),
      trace read (.content (.start .auto) held)
        (cs.map fun c => Part.text (String.singleton c)) =
        (.content (.start .auto) (held ++ cs), []) from this s.toList []
  intro cs
  induction cs with
  | nil => simp
  | cons c cs ih =>
    intro held
    simp [trace, read, ordinary, Grammar.route, ih, List.append_assoc]

private theorem think_auto (s : String) :
    Reads (At (.start .auto)) (bytes s ++ closing "think") (At .afterThink)
      (Grammar.release .reasoning s) := by
  have last := tag (.start .auto) s.toList .closing "think" .afterThink
    (Grammar.release .reasoning s) (by simp) (by rw [String.ofList_toList]; rfl)
  exact (undecided s).append last

private theorem response_auto (s : String) :
    Reads (At (.start .auto)) (bytes s ++ closing "response") (At .afterResponse)
      (Grammar.release .response s) := by
  have last := tag (.start .auto) s.toList .closing "response" .afterResponse
    (Grammar.release .response s) (by simp) (by rw [String.ofList_toList]; rfl)
  exact (undecided s).append last

private theorem answer (s : String) :
    Reads (At .afterThink) (opening "response" ++ (bytes s ++ closing "response"))
      (At .afterResponse) (spoken .response s) :=
  (openTag .afterThink "response" .response [] (by simp) rfl).append (response s)

private theorem tagged (a : Assistant) (z : Zone) (style : Style)
    (fromStart : z = .start .tagged ∨ z = .insideMessage)
    (direct : style ≠ .unknownPrefill) :
    Reads (At z) a.explicit (At .afterResponse) (a.lines style) := by
  have noWait : (match style with | .unknownPrefill => true | _ => false) = false := by
    cases style <;> first | contradiction | rfl
  cases ha : a.reasoning with
  | none =>
    have first : Reads (At z) (opening "response") (At .response) [] := by
      rcases fromStart with rfl | rfl <;> exact openTag _ _ _ _ (by simp) rfl
    simpa [Assistant.explicit, Assistant.lines, Assistant.suffix, ha, noWait, speech,
      List.append_assoc] using first.append (response a.content)
  | some t =>
    have first : Reads (At z) (opening "think") (At .think) [] := by
      rcases fromStart with rfl | rfl <;> exact openTag _ _ _ _ (by simp) rfl
    simpa [Assistant.explicit, Assistant.lines, Assistant.suffix, ha, noWait, speech,
      List.append_assoc] using (first.append (think t)).append (answer a.content)

theorem channels (a : Assistant) (style : Style) :
    Reads (start (a.mode style)) (a.channels style) (At .afterResponse) (a.lines style) := by
  cases style with
  | completion =>
    cases ha : a.reasoning with
    | none => simpa [start, At, Assistant.mode, Assistant.channels, Assistant.lines,
        Assistant.suffix, ha, speech] using response_prefix a.content
    | some t => simpa [start, At, Assistant.mode, Assistant.channels, Assistant.lines,
        Assistant.suffix, ha, speech, List.append_assoc] using
        (think_prefix t).append (answer a.content)
  | unknownPrefill =>
    cases ha : a.reasoning with
    | none => simpa [start, At, Assistant.mode, Assistant.channels, Assistant.lines,
        Assistant.suffix, ha, speech] using response_auto a.content
    | some t => simpa [start, At, Assistant.mode, Assistant.channels, Assistant.lines,
        Assistant.suffix, ha, speech, List.append_assoc] using
        (think_auto t).append (answer a.content)
  | channels => exact tagged a _ _ (.inl rfl) (by simp)
  | message name =>
    have first : Reads (At (.start .tagged)) (messageOpen name) (At .insideMessage) [] := by
      cases name with
      | none => exact openTag _ _ _ _ (by simp) rfl
      | some n =>
        let hdr := attr "message role=\"assistant\" name=\"" n
        have h : Tag.assistant hdr = true := assistant_ok n
        have other : hdr ≠ "think" ∧ hdr ≠ "response" ∧ hdr ≠ "tools" := by
          have he : hdr.toList.head? = some 'm' := rfl
          refine ⟨?_, ?_, ?_⟩ <;> intro e <;> rw [e] at he <;> contradiction
        apply openTag _ hdr _ _ (by simp)
        simp [Grammar.tag, Grammar.first, h, other]
    exact first.append (tagged a _ (.message name) (.inr rfl) (by simp))

theorem beforeEnd (a : Assistant) (style : Style) (h : a.Named) :
    Reads (start (a.mode style)) (a.beforeEnd style) (At .messageClosed)
      (a.lines style ++ toolItems a.calls) := by
  rw [Assistant.beforeEnd, List.append_assoc]
  exact (channels a style).append (tools a.calls h)

end Reads
end Kimi.Spec
