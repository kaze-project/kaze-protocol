import DeepSeek.Reader
import DeepSeek.Writer

/-!
The three push rules define the byte pipeline. `fastPipeline` specializes
frequent ASCII transitions. For sinks supporting concatenation, `runId`
also handles a whole, delimiter-free UTF-8 piece at once. Neither shortcut
requires trusting any extra metadata in the vocabulary.
-/
namespace DeepSeek.Parser
open Kaze
open Glimmer (Utf8)
variable {A : Type}

abbrev Pipeline (A : Type) := Utf8 × Reader × Writer × A

@[inline] def pipeline (ts : Tools) (k : Sink A Event) : Sink (Pipeline A) Octet :=
  Rule.push decode (Rule.push Reader.step (Rule.push (Writer.step ts) k))

def dispatch (ts : Tools) (k : Sink A Event) (r : Reader) (w : Writer) (a : A)
    (c : Char) : Reader × Writer × A :=
  Rule.push Reader.step (Rule.push (Writer.step ts) k) (r,w,a) (.atom (.char c))

/-- Forward complete scalars without allocating intermediate lists. -/
@[inline] def nextChar (ts : Tools) (k : Sink A Event) (r : Reader) (w : Writer) (a : A)
    (c : Char) : Reader × Writer × A :=
  match r with
  | .thinking => (r, w, k a (.text .reasoning (String.singleton c)))
  | .span .content [] =>
    if c == '<' || c == '\n' then dispatch ts k r w a c
    else (r, w, k a (.text .content (String.singleton c)))
  | .span .value [] =>
    if c == '<' then dispatch ts k r w a c
    else
      match w with
      | .call i root ks ok (.active key h v) =>
        let v' := match v with
          | .quoted => Value.quoted
          | .json cursor => Value.json (cursor.step c)
          | .infer raw => Value.infer (raw.push c)
        (r, .call i root ks ok (.active key h v'), k a (.data i v.encoding (String.singleton c)))
      | _ => (r, w, a)
  | .tag e (.body b s) =>
    if c == '>' then dispatch ts k r w a c else (.tag e (.body b (s.push c)),w,a)
  | _ => dispatch ts k r w a c

@[inline] def fastPipeline (ts : Tools) (k : Sink A Event) : Sink (Pipeline A) Octet
  | (.ready, r, w, a), .byte b =>
    if b < 128 then (.ready, nextChar ts k r w a (Char.ofNat b.toNat))
    else pipeline ts k (.ready,r,w,a) (.byte b)
  | p, x => pipeline ts k p x

@[inline] def literalIn (r : Reader) (c : Char) : Bool :=
  match r with
  | .thinking => true
  | .span .value _ => c != '<'
  | _ => c != '<' && c != '\n'

/-- One nonempty ordinary BPE piece, or fall back to the byte pipeline.
The caller checks the range once and retains the original parser state. -/
def plain (v : Vocab) (r : Reader) (s : String) (u : Utf8) (i : Nat) : Nat → Option String
  | 0 => match u with
    | .ready => some s
    | _ => none
  | n+1 =>
    match u.ingest (v.atByte i) with
    | (next, []) => plain v r s next (i+1) n
    | (.ready, [.char c]) =>
      if literalIn r c then plain v r (s.push c) .ready (i+1) n
      else none
    | _ => none

@[inline] def isRun (u : Utf8) (r : Reader) : Bool :=
  match u, r with
  | .ready, .thinking | .ready, .span _ [] => true
  | _, _ => false

@[inline] def pushRun (k : Sink A Event) (r : Reader) (w : Writer) (a : A) (s : String) : Pipeline A :=
  (.ready, r, match r with
    | .thinking => (w, k a (.text .reasoning s))
    | .span .content _ => (w, k a (.text .content s))
    | _ =>
      match w with
      | .call i root ks ok (.active key h v) =>
        (.call i root ks ok (.active key h (v.append s)), k a (.data i v.encoding s))
      | _ => (w, a))

@[inline] def runId (v : Vocab) (ts : Tools) (k : Sink A Event) (p : Pipeline A) (id : Nat) : Pipeline A :=
  if Vocab.ordinary id then
    let lo := v.offset id
    let hi := v.offset (id+1)
    if lo < hi ∧ hi ≤ v.bytes.size then
      let n := hi-lo
      let body := if isRun p.1 p.2.1 then plain v p.2.1 "" .ready lo n else none
      match body with
      | some s => pushRun k p.2.1 p.2.2.1 p.2.2.2 s
      | none => v.readRange (fastPipeline ts k) p lo n
    else fastPipeline ts k p (.invalid id)
  else fastPipeline ts k p (Vocab.control id)

end DeepSeek.Parser
