import Kimi.Input

/-! Load the checkpoint's original tiktoken.model. This is the only
checkpoint file needed at run time. The file loader is outside the parser
proof. The independent test re-reads every rank using Python's base64. -/
namespace Kimi.Vocab

@[inline] private def digit (c : Nat) : Nat :=
  if 65 ≤ c && c ≤ 90 then c - 65
  else if 97 ≤ c && c ≤ 122 then c - 71
  else if 48 ≤ c && c ≤ 57 then c + 4
  else if c == 43 then 62
  else if c == 47 then 63
  else 64

/-- Each record consists of padded base64, a space and its decimal BPE
rank. Reject missing, empty, out-of-order and oversized entries. -/
def read (data : ByteArray) : Except String Vocab := do
  let mut entries : Array Entry := Array.emptyWithCapacity count
  let mut bs := ByteArray.empty
  let mut bits := 0
  let mut acc := 0
  let mut pads := 0
  let mut inRank := false
  let mut digits := 0
  let mut rank := 0
  for b in data do
    let c := b.toNat
    if inRank then
      if c == 10 then
        if digits == 0 || rank != entries.size || rank ≥ count then
          throw s!"expected vocabulary rank {entries.size}"
        entries := entries.push (Entry.ofBytes bs)
        bs := ByteArray.empty
        bits := 0
        acc := 0
        pads := 0
        inRank := false
        rank := 0
        digits := 0
      else if 48 ≤ c && c ≤ 57 && digits < 6 then
        rank := 10 * rank + c - 48
        digits := digits + 1
      else throw s!"malformed rank at {entries.size}"
    else if c == 32 then
      if acc != 0 || bits != 2 * pads || bs.isEmpty || bs.size > 256 then
        throw s!"invalid token at {entries.size}"
      inRank := true
    else if c == 61 && pads < 2 then
      pads := pads + 1
    else
      let d := digit c
      if d ≥ 64 || pads != 0 || bs.size > 256 then
        throw s!"malformed base64 at {entries.size}"
      acc := 64 * acc + d
      bits := bits + 6
      if bits ≥ 8 then
        bits := bits - 8
        bs := bs.push (acc >>> bits).toUInt8
        acc := acc % (1 <<< bits)
  if entries.size != count || inRank || !bs.isEmpty || bits != 0 || pads != 0 then
    throw s!"expected {count} LF-terminated vocabulary entries"
  return ⟨entries⟩

def defaultPath : IO System.FilePath := do
  if let some path ← IO.getEnv "KIMI_VOCAB" then return path
  let bin ← IO.appDir
  for base in ([".", bin, bin / "..", bin / "../../..", "/models/target"] :
      List System.FilePath) do
    for file in ["data/tiktoken.model", "tiktoken.model"] do
      let path := base / file
      if ← path.pathExists then return path
  throw (IO.userError "set KIMI_VOCAB or pass --vocab PATH/to/tiktoken.model")

def load (path : System.FilePath) : IO Vocab := do
  let bytes ← IO.FS.readBinFile path
  IO.ofExcept (read bytes)

end Kimi.Vocab
