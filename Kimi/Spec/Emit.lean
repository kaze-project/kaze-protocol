import Kimi.Spec.Arguments

namespace Kimi.Spec

def Ledger.close (l : Ledger) (n : String) (ix : Option String) (body : Args) : Ledger :=
  {l with past := l.past ++ [⟨n, ix, body⟩], active := none}

def Ledger.set (l : Ledger) (n : String) (ix : Option String) (d : Draft) : Ledger :=
  {l with active := some ⟨n, ix, d⟩}

/-- Interpret the ordered XTML items. The semantics is total, even for
unreachable combinations of items. A call can close only between values. -/
def emit (ts : Tools) (l : Ledger) (x : Item) : Ledger × List Event :=
  let i := l.past.length
  match l.active, x with
  | _, .text ch s => (l, [.text ch s])
  | none, .beginCall name ix =>
    (l.set name ix (.fields []), [.start i ⟨name, ix, ts.contains name⟩])
  | none, .endTools =>
    ({l with sealedCount := max l.sealedCount i}, [.seal i])
  | some ⟨n, ix, .fields fs⟩, .beginValue (.field k ty) =>
    (l.set n ix (.field fs k ty ""),
      [.beginValue i (.field k ty) fs.isEmpty ((check fs).keys.contains k)])
  | some ⟨n, ix, .fields []⟩, .beginValue .json =>
    (l.set n ix (.raw ""), [.beginValue i .json true false])
  | some ⟨n, ix, .field fs k ty raw⟩, .data s =>
    (l.set n ix (.field fs k ty (raw ++ s)), [.data i (ty == .string) s])
  | some ⟨n, ix, .raw raw⟩, .data s =>
    (l.set n ix (.raw (raw ++ s)), [.data i false s])
  | some ⟨n, ix, .field fs k ty raw⟩, .endValue =>
    let f := Field.mk k ty raw
    (l.set n ix (.fields (fs ++ [f])), [.endValue i (.field k ty) f.actual])
  | some ⟨n, ix, .raw s⟩, .endValue =>
    (l.set n ix (.afterRaw s), [.endValue i .json (Glimmer.JsonText.classify s)])
  | some ⟨n, ix, .fields fs⟩, .endCall =>
    (l.close n ix (.fields fs),
      [.close i (if fs.isEmpty then .empty else .fields) (Args.fields fs).problem])
  | some ⟨n, ix, .afterRaw s⟩, .endCall =>
    (l.close n ix (.raw s), [.close i .json (Args.raw s).problem])
  | _, _ => (l, [])

end Kimi.Spec
