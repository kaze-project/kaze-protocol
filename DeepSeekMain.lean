import DeepSeek.Parser

/-! A persistent JSON Lines adapter. No model or tokenizer service is required. -/
open DeepSeek

namespace DeepSeek.Cli

def reason : End → String
  | .eos => "eos" | .stop => "stop" | .length => "length"
  | .cancelled => "cancelled" | .eof => "eof"

def fault : Fault → String
  | .invalidToken _ => "invalidToken" | .invalidUtf8 => "invalidUtf8"
  | .unexpectedThinkingMarker => "unexpectedThinkingMarker" | .invalidTag => "invalidTag"
  | .trailingContent => "trailingContent" | .incompleteUtf8 => "incompleteUtf8"
  | .incompleteReasoning => "incompleteReasoning" | .incompleteMarker => "incompleteMarker"
  | .incompleteTool => "incompleteTool"

def zone : Zone → String
  | .thinking => "thinking" | .content => "content"
  | .tag .firstInvoke => "beforeInvoke" | .tag .nextInvoke => "afterInvoke"
  | .tag .parameter => "inInvoke" | .value => "inValue" | .afterBlock => "afterBlock"

def kind : Kind → String
  | .string => "string" | .integer => "integer" | .number => "number"
  | .null => "null" | .boolean => "boolean" | .object => "object" | .array => "array"

def flag : Flag → Json
  | .string => .bool true
  | .json => .bool false
  | .unspecified => .null

def encoding : Encoding → String
  | .quoted => "quoted" | .verbatim => "verbatim" | .infer => "infer"

def option {A : Type} (f : A → Json) (x : Option A) : Json := (x.map f).getD .null

def status (s : Status) : Json :=
  .mkObj [("zone", zone s.zone), ("terminal", s.terminal), ("normalEnd", s.normalEnd),
    ("reason", option (fun r => .str (reason r)) s.reason),
    ("fault", option (fun f => .str (fault f)) s.fault),
    ("invalidToken", match s.fault with | some (.invalidToken i) => (i : Json) | _ => .null),
    ("closed", s.closed), ("current", option (fun i => (i : Json)) s.current),
    ("blockClosed", s.blockClosed), ("heldAtoms", s.heldAtoms), ("heldBytes", s.heldBytes)]

def info (x : CallInfo) : List (String × Json) :=
  [("name", x.name), ("namespace", option .str x.ns), ("qualifiedName", x.qualifiedName),
   ("registered", x.registered), ("validName", x.validName)]

def issue (x : Issue) : Json :=
  let named := fun (s k : String) => Glimmer.Json.mkObj [("type", s), ("key", k)]
  match x with
  | .unknownTool => .mkObj [("type", "unknownTool")]
  | .invalidName => .mkObj [("type", "invalidName")]
  | .duplicate k => named "duplicate" k
  | .missingFlag k => named "missingFlag" k
  | .invalidJson k => named "invalidJson" k
  | .unexpected k => named "unexpected" k
  | .typeMismatch k => named "typeMismatch" k
  | .missing k => named "missing" k

def event (e : Event) : Json :=
  let indexed := fun (s : String) (i : Nat) (kvs : List (String × Json)) =>
    let notes := if e.issues.isEmpty then [] else [("issues", Glimmer.Json.arr (e.issues.map issue).toArray)]
    Glimmer.Json.mkObj (("type", s) :: ("index", i) :: ("arguments", e.arguments) :: (kvs ++ notes))
  match e with
  | .text ch s => .mkObj [("type", "text"),
      ("channel", if ch == .reasoning then "reasoning" else "content"), ("text", s)]
  | .start i c => indexed "call" i (info c)
  | .field i k f enc _ extra => indexed "parameter" i
    [("key", k), ("string", flag f), ("encoding", encoding enc), ("unexpected", extra)]
  | .data i _ s => indexed "data" i [("raw", s)]
  | .endField i k ty _ mismatch => indexed "endParameter" i
    [("key", k), ("valueType", option (fun t => .str (kind t)) ty), ("mismatch", mismatch)]
  | .duplicate i k => indexed "duplicate" i [("key", k)]
  | .close i valid missing => indexed "close" i
    [("complete", valid), ("missing", .arr (missing.map Glimmer.Json.str).toArray)]
  | .seal n => .mkObj [("type", "blockClosed"), ("count", n)]

def preview (p : Preview) : Json := .mkObj [("key", p.key), ("string", flag p.flag), ("raw", p.raw)]

def call (r : Result) (c : Call) : Json :=
  .mkObj (info c.info ++ [("index", (c.index : Json)), ("arguments", c.arguments),
    ("closed", c.closed), ("complete", c.complete), ("blockClosed", r.output.blockClosed c.index),
    ("clean", c.clean), ("candidate", r.candidate c.index), ("issues", .arr (c.issues.map issue)),
    ("preview", option preview c.preview)])

def output (r : Result) : Json := .mkObj [
  ("reasoning", r.output.reasoning), ("content", r.output.content),
  ("calls", .arr (r.output.calls.map (call r))), ("sealedCount", r.output.sealedCount)]

def ids (j : Json) : Except String (Array TokenId) := do
  let a ← (← j.getObjVal? "tokens").getArr?
  a.mapM Glimmer.Json.getNat?

def tools (j : Json) : Except String Tools := do
  match j.getObjValD "tools" with
  | .null => return []
  | t => Tools.fromJson t

def mode (j : Json) : Except String Mode := do
  let mut m := none
  if let some prompt := j.lookup "prompt_tokens" then
    let tokens ← (← prompt.getArr?).mapM Glimmer.Json.getNat?
    let some actual := Mode.fromPrompt? tokens | throw "unrecognized prompt ending, expected a thinking or task token"
    m := some actual
  for key in ["mode", "thinking_mode"] do
    if let some x := j.lookup key then
      let chosen ← match x with
        | .str "thinking" => pure Mode.thinking
        | .str "chat" => pure Mode.chat
        | _ => throw "mode must be thinking or chat"
      if m.any (· != chosen) then throw "conflicting start modes"
      m := some chosen
  return m.getD .thinking

def ending (j : Json) : Except String End := do
  match j.getObjValD "end" with
  | .null | .str "eof" => return .eof
  | .str "stop" => return .stop
  | .str "length" => return .length
  | .str "cancelled" => return .cancelled
  | .str "eos" => return .eos
  | _ => throw "end must be eof, stop, length, cancelled or eos"

structure Session where
  parser : Parser
  collected : Option Output

inductive Request where
  | batch (tools : Tools) (mode : Mode) (ids : Array TokenId) (reason : Option End)
  | start (tools : Tools) (mode : Mode) (collect : Bool)
  | feed (ids : Array TokenId)
  | snapshot
  | finish (reason : End)

def prepare (j : Json) : Except String Request := do
  let op ← ((j.lookup "op").getD (.str "parse")).getStr?
  if op != "parse" && op != "feed" && (j.lookup "tokens").isSome then
    throw "pass tokens to parse or feed"
  match op with
  | "parse" =>
    let e ← match j.getObjValD "end" with
      | .str "live" => pure none
      | _ => some <$> ending j
    return .batch (← tools j) (← mode j) (← ids j) e
  | "start" =>
    let keep ← ((j.lookup "collect").getD (.bool true)).getBool?
    return .start (← tools j) (← mode j) keep
  | "feed" => return .feed (← ids j)
  | "snapshot" => return .snapshot
  | "finish" => return .finish (← ending j)
  | _ => throw "op must be parse, start, feed, snapshot or finish"

def streamed (o : Option Output) (q : Parser × Array Event) (final : Bool) :
    Option Session × Json :=
  let (p, es) := q
  let out := o.map (·.consume es)
  let extra := if final then out.toList.map (fun a => ("output", output ⟨a, p.status⟩)) else []
  (some ⟨p, out⟩, .mkObj (("events", .arr (es.map event)) ::
    ("status", status p.status) :: extra))

def dispatch (v : Vocab) (s : Option Session) (r : Request) : Option Session × Json :=
  match r, s with
  | .batch ts m xs e, _ =>
    let y := observe v ts xs m e
    (s, .mkObj [("output", output y), ("status", status y.status)])
  | .start ts m keep, _ =>
    let p := Parser.new v ts m
    (some ⟨p, if keep then some {} else none⟩,
      .mkObj [("events", .arr #[]), ("status", status p.status)])
  | .feed xs, some ⟨p, o⟩ => streamed o (p.feed xs) false
  | .finish e, some ⟨p, o⟩ => streamed o (p.finish e) true
  | .snapshot, some ⟨p, some o⟩ =>
    (s, .mkObj [("output", output ⟨o, p.status⟩), ("status", status p.status)])
  | .snapshot, some _ => (s, .mkObj [("error", "snapshot requires collect=true")])
  | _, none => (none, .mkObj [("error", "start a turn first")])

def defaultVocab : IO System.FilePath := do
  if let some path ← IO.getEnv "DEEPSEEK_VOCAB" then return path
  let file : System.FilePath := "data/deepseek-v41.bpe"
  if ← file.pathExists then return file
  let bin ← IO.appDir
  for base in [bin, bin / "..", bin / "../../.."] do
    if ← (base / file).pathExists then return base / file
  throw (IO.userError "cannot locate data/deepseek-v41.bpe, supply --vocab FILE")

def help : String :=
  "deepseek [--vocab FILE]\nOne JSON request per line. Use newly generated token IDs only.\n" ++
  "  {\"tokens\":[30594,128822,23166,1]}\n" ++
  "  {\"op\":\"start\",\"mode\":\"chat\",\"tools\":[],\"collect\":true}\n" ++
  "  {\"op\":\"feed\",\"tokens\":[23166,21716,240,1]}\n" ++
  "  {\"op\":\"finish\",\"end\":\"stop\"}\n" ++
  "See docs/DEEPSEEK.md for the event contract and completion checks."

def run (v : Vocab) : IO Unit := do
  let input ← IO.getStdin
  let stdout ← IO.getStdout
  let mut state : Option Session := none
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    match (Glimmer.Json.parse line).bind prepare with
    | .ok r =>
      let (next, response) := dispatch v state r
      state := next
      stdout.putStrLn response.compress
    | .error msg => stdout.putStrLn (Glimmer.Json.mkObj [("error", msg)]).compress
    stdout.flush

end DeepSeek.Cli

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["-h"] => IO.println Cli.help
  | [] => Cli.run (← Vocab.load (← Cli.defaultVocab))
  | ["--vocab", path] => Cli.run (← Vocab.load path)
  | _ => IO.eprintln Cli.help; return 2
  return 0
