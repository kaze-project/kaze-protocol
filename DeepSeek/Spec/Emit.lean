import DeepSeek.Spec.Document

namespace DeepSeek.Spec
open Kaze
open Glimmer (Hint)

/-- Event rules for the abstract document. The `Document.view` projection
is independent of these rules. In particular, no deltas are parsed back
into fields to decide whether a call is complete. -/
def opening (ts : Tools) (i : Nat) (inv : Invocation) (k : String) (f : Flag) : Event :=
  let s := inv.summary ts
  let prop := Glimmer.Schema.property (inv.root ts) k
  if s.keys.contains k then .duplicate i k
  else .field i k f (f.encoding prop.hint) s.keys.isEmpty prop.unexpected

def payload (ts : Tools) (i : Nat) (inv : Invocation) (p : Parameter) (s : String) : List Event :=
  if (inv.summary ts).keys.contains p.key then []
  else
    let h := (Glimmer.Schema.property (inv.root ts) p.key).hint
    [.data i (p.flag.encoding h) s]

def ending (ts : Tools) (i : Nat) (inv : Invocation) (p : Parameter) : List Event :=
  if (inv.summary ts).keys.contains p.key then []
  else
    let h := (Glimmer.Schema.property (inv.root ts) p.key).hint
    let m := p.member h
    let tail := match p.flag.encoding h with
      | .quoted => "\""
      | .verbatim => ""
      | .infer => m.value
    [.endField i p.key m.kind tail (m.kind.any (fun k => !Hint.admits h k))]

def emit (ts : Tools) : Rule Document Item Event
  | d, .text .reasoning s => ({d with reasoning := d.reasoning ++ s}, [.text .reasoning s])
  | d, .text .content s => ({d with content := d.content ++ s}, [.text .content s])
  | ⟨r,t,xs,.gap,n⟩, .invoke name =>
    (⟨r,t,xs,.call {name},n⟩, [.start xs.length (Tools.describe ts name)])
  | ⟨r,t,xs,.gap,n⟩, .endBlock =>
    (⟨r,t,xs,.gap,max n xs.length⟩, [.seal xs.length])
  | ⟨r,t,xs,.call inv,n⟩, .parameter k f =>
    (⟨r,t,xs,.value inv ⟨k,f,""⟩,n⟩, [opening ts xs.length inv k f])
  | ⟨r,t,xs,.value inv p,n⟩, .data s =>
    (⟨r,t,xs,.value inv {p with raw := p.raw ++ s},n⟩, payload ts xs.length inv p s)
  | ⟨r,t,xs,.value inv p,n⟩, .endParameter =>
    (⟨r,t,xs,.call (inv.add p),n⟩, ending ts xs.length inv p)
  | ⟨r,t,xs,.call inv,n⟩, .endInvoke =>
    let s := inv.summary ts
    (⟨r,t,xs ++ [inv],.gap,n⟩, [.close xs.length s.valid (s.missing (inv.root ts))])
  | d, _ => (d, [])

end DeepSeek.Spec
