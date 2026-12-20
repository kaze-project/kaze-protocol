/-! Streaming one Glimmer ATEM string value, starting after its opening tag. -/
namespace Kaze.Glimmer
open List

abbrev Bytes := List UInt8
def closeTag : Bytes := "</atem:parameter>".toUTF8.data.toList

/-- A closed value leaves the remaining bytes for the enclosing tool parser.
    An incomplete value is diagnostic data and must never trigger a tool. -/
inductive EndState where
  | incomplete
  | closed (rest : Bytes)
  deriving Repr, DecidableEq

/-- Batch semantics. The first literal closing tag wins. -/
def reference : Bytes → Bytes × EndState
  | [] => ([], .incomplete)
  | b :: bs =>
    if closeTag <+: b :: bs then ([], .closed ((b :: bs).drop closeTag.length))
    else
      let (out, status) := reference bs
      (b :: out, status)

inductive State where
  | pending (possibleTag : Bytes)
  | closed (rest : Bytes)
  deriving Repr, DecidableEq

/-- Only emit bytes that cannot be the start of the delimiter. -/
def scan : Bytes → Bytes × State
  | [] => ([], .pending [])
  | b :: bs =>
    if closeTag <+: b :: bs then ([], .closed ((b :: bs).drop closeTag.length))
    else if b :: bs <+: closeTag then ([], .pending (b :: bs))
    else
      let (out, next) := scan bs
      (b :: out, next)

def feed : State → Bytes → Bytes × State
  | .pending buf, chunk => scan (buf ++ chunk)
  | .closed rest, chunk => ([], .closed (rest ++ chunk))

def finish : State → Bytes × EndState
  | .pending buf => (buf, .incomplete)
  | .closed rest => ([], .closed rest)

private def prepend {α} (out : Bytes) (r : Bytes × α) : Bytes × α :=
  (out ++ r.1, r.2)

/-- Collect the emitted deltas, retaining the state at the last boundary. -/
def stream (s : State) : List Bytes → Bytes × State
  | [] => ([], s)
  | c :: cs =>
    let (out, next) := feed s c
    prepend out (stream next cs)

def parse (chunks : List Bytes) : Bytes × EndState :=
  let (out, next) := stream (.pending []) chunks
  prepend out (finish next)

private theorem scan_append (xs ys : Bytes) :
    scan (xs ++ ys) = prepend (scan xs).1 (feed (scan xs).2 ys) := by
  induction xs with
  | nil => simp [scan, feed, prepend]
  | cons b bs ih =>
    have ext := prefix_append (b :: bs) ys
    by_cases hit : closeTag <+: b :: bs
    · have h := hit.trans ext
      have d := drop_append_of_le_length (l₂ := ys) hit.length_le
      simp only [cons_append] at h d ⊢
      simp [scan, hit, h, d, feed, prepend]
    by_cases wait : b :: bs <+: closeTag
    · rw [show scan (b :: bs) = ([], .pending (b :: bs)) by simp [scan, hit, wait]]
      simp [feed, prepend]
    have miss : ¬closeTag <+: (b :: bs) ++ ys :=
      fun h => (prefix_or_prefix_of_prefix h ext).elim hit wait
    have emit : ¬(b :: bs) ++ ys <+: closeTag := fun h => wait (ext.trans h)
    simp only [cons_append] at miss emit ⊢
    simp [scan, hit, wait, miss, emit, ih, prepend]

private theorem scan_chunks (xs : Bytes) (chunks : List Bytes) :
    scan (xs ++ chunks.flatten) =
      prepend (scan xs).1 (stream (scan xs).2 chunks) := by
  induction chunks generalizing xs with
  | nil => simp [stream, prepend]
  | cons c cs ih =>
    rw [flatten_cons, ← append_assoc, ih (xs ++ c), scan_append xs c]
    simp [stream, prepend]

theorem chunk_invariance (chunks : List Bytes) :
    stream (.pending []) chunks = scan chunks.flatten := by
  simpa [scan, prepend] using (scan_chunks [] chunks).symm

private theorem pending_prefix (xs buf : Bytes) (h : (scan xs).2 = .pending buf) :
    buf <+: closeTag ∧ buf.length < closeTag.length := by
  induction xs with
  | nil =>
    simp [scan] at h
    subst buf
    exact ⟨by simp, by decide⟩
  | cons b bs ih =>
    by_cases hit : closeTag <+: b :: bs
    · simp [scan, hit] at h
    by_cases wait : b :: bs <+: closeTag
    · simp [scan, hit, wait] at h
      subst buf
      refine ⟨wait, Nat.lt_of_le_of_ne wait.length_le ?_⟩
      intro eq
      apply hit
      rw [wait.eq_of_length eq]
      simp
    apply ih
    simpa [scan, hit, wait] using h

private theorem short_input (xs : Bytes) (small : xs.length < closeTag.length) :
    reference xs = (xs, .incomplete) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have miss : ¬closeTag <+: b :: bs := fun h => Nat.not_le_of_lt small h.length_le
    simp [reference, miss, ih (by simp at small; omega)]

private theorem finish_scan (xs : Bytes) :
    reference xs = prepend (scan xs).1 (finish (scan xs).2) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    by_cases hit : closeTag <+: b :: bs
    · simp [reference, scan, hit, prepend, finish]
    by_cases wait : b :: bs <+: closeTag
    · have pending : (scan (b :: bs)).2 = .pending (b :: bs) := by simp [scan, hit, wait]
      rw [short_input _ (pending_prefix _ _ pending).2]
      simp [scan, hit, wait, finish, prepend]
    simp [reference, scan, hit, wait, ih, prepend]

theorem parser_correct (chunks : List Bytes) :
    parse chunks = reference chunks.flatten := by
  simp only [parse, chunk_invariance, finish_scan]

/-- No future bytes can invalidate the value bytes already sent. -/
theorem prefix_safe (chunks : List Bytes) (future : Bytes) :
    (stream (.pending []) chunks).1 <+: (reference (chunks.flatten ++ future)).1 := by
  rw [chunk_invariance, finish_scan, scan_append]
  simp [prepend]

/-- Between chunks only a proper prefix of the 17-byte tag can be pending. -/
theorem pending_bound (chunks : List Bytes) (buf : Bytes)
    (h : (stream (.pending []) chunks).2 = .pending buf) :
    buf <+: closeTag ∧ buf.length ≤ 16 := by
  rw [chunk_invariance] at h
  obtain ⟨pre, len⟩ := pending_prefix _ _ h
  rw [show closeTag.length = 17 by decide] at len
  exact ⟨pre, by omega⟩

end Kaze.Glimmer
