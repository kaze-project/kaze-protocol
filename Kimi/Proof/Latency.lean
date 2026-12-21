import Kimi.Proof.Bounds

/-! No extra token of lookahead for a decoded run. The premise also
allows a character that starts before this feed or an incomplete trailing
scalar. For aligned UTF-8 runs, 'Spec.decode_string' supplies it directly. -/
namespace Kimi.Parser
open Kaze.Rule (trace)

def Decodes (p : Parser) (xs : Array TokenId) (s : String) : Prop :=
  (trace Spec.utf8 p.utf.pending (Spec.expand p.vocab xs.toList)).2 = Spec.letters s

theorem Decodes.aligned (p : Parser) (xs : Array TokenId) (s : String)
    (hu : p.utf = .ready) (e : Spec.expand p.vocab xs.toList = Spec.bytes s) :
    p.Decodes xs s := by
  simp only [Decodes, hu, Glimmer.Utf8.pending, e, Spec.decode_string]

private theorem feed_decoded (p : Parser) (xs : Array TokenId) (s : String)
    (he : p.Decodes xs s) (ne : s ≠ "") :
    (p.feed xs).2 =
      (consume p.tools Batch.add (p.reader, p.writer, {}) (.text s)).2.2.flush := by
  have h := consume_joins p.tools Batch.add Batch.compatible
  have eq := Decode.refines.trace_eq p.utf (Spec.expand p.vocab xs.toList)
  simp only [Decodes, ← eq, Prod.map, id_eq] at he
  simp only [feed, feedWith, Decode.feed_eq _ _ h, pack, unpack]
  unfold Decode.push
  rw [Kaze.Rule.push_eq]
  simp only [he, Decode.fold_letters _ h _ _ ne]

/-- The entire reasoning/response run is released by the current feed. -/
theorem text_now (p : Parser) (xs : Array TokenId) (s : String)
    (he : p.Decodes xs s) (ne : s ≠ "") (z dest : Zone) (held : String) (ch : Channel)
    (hr : p.reader = .body z held) (rt : Grammar.route z = .say ch dest) :
    (p.feed xs).2 = #[.text ch s] := by
  rw [feed_decoded p xs s he ne]
  simp only [consume, Kaze.Rule.push, hr, Reader.body_text, Reader.span, rt]
  rfl

/-- Even non-string fields are streamed, including malformed prefixes.
Their declared type alone decides the quoting rule. -/
theorem field_now (p : Parser) (xs : Array TokenId) (s : String)
    (he : p.Decodes xs s) (ne : s ≠ "") (held : String) (i : Nat) (a : Members)
    (k : String) (ty : Ty) (cur : Glimmer.JsonText.Cursor)
    (hr : p.reader = .body .argument held)
    (hw : p.writer = .call i (.field a k ty cur)) :
    (p.feed xs).2 = #[.data i (ty == .string) s] := by
  rw [feed_decoded p xs s he ne, hr, hw]; rfl

theorem raw_now (p : Parser) (xs : Array TokenId) (s : String)
    (he : p.Decodes xs s) (ne : s ≠ "") (held : String) (i : Nat)
    (cur : Glimmer.JsonText.Cursor) (hr : p.reader = .body .json held)
    (hw : p.writer = .call i (.raw cur)) : (p.feed xs).2 = #[.data i false s] := by
  rw [feed_decoded p xs s he ne, hr, hw]; rfl

end Kimi.Parser
