import Glimmer.Parser

/-! JSON Lines transport. Parsing of model output lives entirely in Glimmer. -/
open Glimmer

namespace Cli

def reason : End → String
  | .eot => "eot" | .eos => "eos" | .stop => "stop" | .length => "length"
  | .cancelled => "cancelled" | .eof => "eof"

def fault : Fault → String
  | .invalidToken _ => "invalidToken" | .invalidUtf8 => "invalidUtf8"
  | .invalidHeader => "invalidHeader" | .invalidTag => "invalidTag"
  | .interruptedTool => "interruptedTool" | .incompleteHeader => "incompleteHeader"
  | .incompleteTool => "incompleteTool" | .incompleteUtf8 => "incompleteUtf8"

def channel : Channel → String
  | .reasoning => "reasoning" | .commentary => "commentary" | .user => "user"
  | .developer => "developer" | .trailing => "afterBlock" | .plain => "plain"

def zone : Zone → String
  | .header .initial => "initial" | .header .between => "between"
  | .header .explicitStart => "header"
  | .body ch => channel ch
  | .tag .block => "beforeBlock" | .tag .firstInvoke => "beforeInvoke"
  | .tag .nextInvoke => "afterInvoke" | .tag .parameter => "inInvoke"
  | .value => "inValue"

def kind : Kind → String
  | .string => "string" | .integer => "integer" | .number => "number"
  | .null => "null" | .boolean => "boolean" | .object => "object" | .array => "array"

def option {A : Type} (f : A → Json) (x : Option A) := (x.map f).getD .null

def status (s : Status) : Json :=
  .mkObj [("zone", zone s.zone), ("terminal", s.terminal),
    ("reason", option (fun r => Json.str (reason r)) s.reason),
    ("fault", option (fun f => Json.str (fault f)) s.fault),
    ("invalidToken", match s.fault with | some (.invalidToken i) => (i : Json) | _ => .null),
    ("closed", s.closed), ("current", option (fun i => (i : Json)) s.current),
    ("heldChars", s.heldChars), ("heldBytes", s.heldBytes)]

def info (x : CallInfo) : List (String × Json) :=
  [("name", x.name), ("emitted", x.emitted), ("recipient", x.recipient),
   ("registered", x.registered), ("aligned", x.aligned)]

def event (e : Event) : Json :=
  let indexed := fun (s : String) (i : Nat) (kvs : List (String × Json)) =>
    Json.mkObj (("type", s) :: ("index", i) :: ("arguments", e.arguments) :: kvs)
  match e with
  | .text ch s => .mkObj [("type", "text"), ("channel", channel ch), ("text", s)]
  | .start i c => indexed "call" i (info c)
  | .field i k _ stream extra => indexed "parameter" i
    [("key", k), ("streamString", stream), ("unexpected", extra)]
  | .commitString i _ => indexed "commitString" i []
  | .raw i _ s => indexed "data" i [("raw", s)]
  | .endField i key ty _ mismatch recovered =>
    indexed "endParameter" i [("key", key), ("valueType", kind ty),
      ("mismatch", mismatch), ("recovered", recovered)]
  | .duplicate i k => indexed "duplicate" i [("key", k)]
  | .close i _ missing => indexed "close" i [("missing", .arr (missing.map Json.str).toArray)]
  | .seal n => .mkObj [("type", "blockClosed"), ("count", n)]

def issue (x : Issue) : Json :=
  let named := fun (s k : String) => Json.mkObj [("type", s), ("key", k)]
  match x with
  | .unknownTool => .mkObj [("type", "unknownTool")]
  | .differentRecipient => .mkObj [("type", "differentRecipient")]
  | .duplicate k => named "duplicate" k
  | .unexpected k => named "unexpected" k
  | .typeMismatch k => named "typeMismatch" k
  | .recovered k => named "recovered" k
  | .missing k => named "missing" k

def preview (p : Preview) : Json := .mkObj [("key", p.key), ("raw", p.raw)]

def call (o : Output) (c : Call) : Json :=
  .mkObj (info c.info ++ [("index", (c.index : Json)), ("arguments", c.arguments),
    ("complete", c.complete), ("blockClosed", o.blockClosed c.index),
    ("clean", o.clean c.index), ("issues", .arr (c.issues.map issue)),
    ("preview", option preview c.preview)])

def output (o : Output) : Json := .mkObj [
  ("reasoning", o.reasoning), ("content", o.content),
  ("commentary", o.commentary), ("answer", o.answer),
  ("calls", .arr (o.calls.map (call o))), ("sealedCount", o.sealedCount)]

def ids (j : Json) : Except String (Array TokenId) := do
  let a ← (← j.getObjVal? "tokens").getArr?
  a.mapM Json.getNat?

def tools (j : Json) : Except String Tools := do
  match j.getObjValD "tools" with
  | .null => return []
  | t => Tools.fromJson t

def ending (j : Json) : Except String End := do
  match j.getObjValD "end" with
  | .null | .str "eof" => return .eof
  | .str "stop" => return .stop
  | .str "length" => return .length
  | .str "cancelled" => return .cancelled
  | .str "eot" => return .eot
  | .str "eos" => return .eos
  | _ => throw "end must be eof, stop, length, cancelled, eot or eos"

structure Session where
  parser : Parser
  collected : Option Output

inductive Request where
  | batch (tools : Tools) (ids : Array TokenId) (reason : End)
  | start (tools : Tools) (collect : Bool)
  | feed (ids : Array TokenId)
  | finish (reason : End)

/-- Check the whole transport request before taking ownership of the parser.
Keeping a backup through a feed would force copies of growing strings. -/
def prepare (j : Json) : Except String Request := do
  let op ← ((j.getObjVal? "op").toOption.getD (.str "parse")).getStr?
  match op with
  | "parse" => return .batch (← tools j) (← ids j) (← ending j)
  | "start" =>
    let keep ← ((j.getObjVal? "collect").toOption.getD (.bool true)).getBool?
    return .start (← tools j) keep
  | "feed" => return .feed (← ids j)
  | "finish" =>
    if (j.getObjVal? "tokens").isOk then throw "use feed for tokens before finish"
    return .finish (← ending j)
  | _ => throw "op must be parse, start, feed or finish"

def streamed (o : Option Output) (q : Parser × Array Event) (final : Bool) :
    Option Session × Json :=
  let (p, es) := q
  let out := o.map (·.consume es)
  let extra := if final then out.toList.map (fun a => ("output", output a)) else []
  (some ⟨p, out⟩, .mkObj (("events", .arr (es.map event)) ::
    ("status", status p.status) :: extra))

def dispatch (v : Vocab) (s : Option Session) (r : Request) : Option Session × Json :=
  match r, s with
  | .batch ts xs e, _ =>
    let result := parse v ts xs e
    (s, .mkObj [("output", output result.output), ("status", status result.status)])
  | .start ts keep, _ =>
    let p := Parser.new v ts
    (some ⟨p, if keep then some {} else none⟩,
      .mkObj [("events", .arr #[]), ("status", status p.status)])
  | .feed xs, some ⟨p, o⟩ => streamed o (p.feed xs) false
  | .finish e, some ⟨p, o⟩ => streamed o (p.finish e) true
  | _, none => (none, .mkObj [("error", "start a turn first")])

def defaultVocab : IO System.FilePath := do
  if let some path ← IO.getEnv "GLIMMER_VOCAB" then return path
  let file : System.FilePath := "data/glimmer.bpe"
  if ← file.pathExists then return file
  let bin ← IO.appDir
  for base in [bin, bin / "..", bin / "../../.."] do
    if ← (base / file).pathExists then return base / file
  throw (IO.userError "cannot locate data/glimmer.bpe, supply --vocab FILE")

def help : String :=
  "glimmer [--vocab FILE]\nRead one JSON request per line from stdin. Examples\n" ++
  "  {\"tokens\":[328,76976,200023,19873,200008]}\n" ++
  "  {\"op\":\"start\",\"tools\":[],\"collect\":true}\n" ++
  "  {\"op\":\"feed\",\"tokens\":[328,76976,200023,19873]}\n" ++
  "  {\"op\":\"finish\",\"end\":\"stop\"}\n" ++
  "See docs/GLIMMER.md for the event contract and completion checks."

def run (v : Vocab) : IO Unit := do
  let input ← IO.getStdin
  let stdout ← IO.getStdout
  let mut state : Option Session := none
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    match (Json.parse line).bind prepare with
    | .ok r =>
      let (next, response) := dispatch v state r
      state := next
      stdout.putStrLn response.compress
    | .error msg => stdout.putStrLn (Json.mkObj [("error", msg)]).compress
    stdout.flush

end Cli

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["-h"] => IO.println Cli.help
  | [] => Cli.run (← Vocab.load (← Cli.defaultVocab))
  | ["--vocab", path] => Cli.run (← Vocab.load path)
  | _ => IO.eprintln Cli.help; return 2
  return 0
