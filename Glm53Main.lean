import Glm53.Parser
import Glm53.Generation

/-! JSON Lines transport. Each input line yields one flushed response.
All interpretation of token ids and tool calls is in the Lean library. -/
open Glm53

namespace Glm53Cli

def reason : End → String
  | .eos => "eos" | .user => "user" | .observation => "observation"
  | .stop => "stop" | .length => "length" | .cancelled => "cancelled" | .eof => "eof"

def fault : Fault → String
  | .invalidToken _ => "invalidToken" | .invalidUtf8 => "invalidUtf8"
  | .incompleteUtf8 => "incompleteUtf8" | .incompleteReasoning => "incompleteReasoning"
  | .incompleteTool => "incompleteTool" | .invalidName => "invalidName"
  | .expectedKeyOrClose => "expectedKeyOrClose" | .expectedValue => "expectedValue"
  | .invalidJson => "invalidJson" | .trailingText => "trailingText"

def channel : Channel → String
  | .reasoning => "reasoning" | .content => "content"

def zone : Zone → String
  | .reasoning => "reasoning" | .content => "content" | .afterCall => "afterCall"
  | .name => "name" | .arguments => "arguments" | .key => "key"
  | .beforeValue => "beforeValue" | .value => "value"

def kind : Kind → String
  | .string => "string" | .integer => "integer" | .number => "number"
  | .null => "null" | .boolean => "boolean" | .object => "object" | .array => "array"

def plan : Plan → String
  | .string => "string" | .json => "json" | .infer => "infer"

def delivery : Delivery → String
  | .escaped => "escaped" | .json => "json" | .preview => "preview"

def option {A : Type} (f : A → Json) (x : Option A) := (x.map f).getD .null

def status (s : Status) : Json :=
  Glimmer.Json.mkObj [("zone", zone s.zone), ("terminal", s.terminal),
    ("reason", option (fun r => .str (reason r)) s.reason),
    ("fault", option (fun f => .str (fault f)) s.fault),
    ("invalidToken", match s.fault with | some (.invalidToken i) => (i : Json) | _ => .null),
    ("closed", s.closed), ("current", option (fun i => (i : Json)) s.current),
    ("heldBytes", s.heldBytes), ("heldChars", s.pending.length),
    ("pending", if s.terminal then .str s.pending else .null)]

def event (e : Event) : Json :=
  let indexed := fun (s : String) (i : Nat) (kvs : List (String × Json)) =>
    Glimmer.Json.mkObj (("type", s) :: ("index", i) :: ("arguments", e.arguments) :: kvs)
  match e with
  | .text ch s => .mkObj [("type", "text"), ("channel", channel ch), ("text", s)]
  | .call i name known => indexed "call" i [("name", name), ("registered", known)]
  | .parameter i k _ p extra => indexed "parameter" i
    [("key", k), ("plan", plan p), ("unexpected", extra)]
  | .commitString i _ => indexed "commitString" i []
  | .data i d s => indexed "data" i [("raw", s), ("delivery", delivery d)]
  | .endParameter i key ty _ mismatch =>
    indexed "endParameter" i [("key", key), ("valueType", kind ty), ("mismatch", mismatch)]
  | .duplicate i k => indexed "duplicate" i [("key", k)]
  | .close i missing => indexed "close" i [("missing", .arr (missing.map Glimmer.Json.str).toArray)]

def issue (x : Issue) : Json :=
  let named := fun (s k : String) => Glimmer.Json.mkObj [("type", s), ("key", k)]
  match x with
  | .unknownTool => .mkObj [("type", "unknownTool")]
  | .duplicate k => named "duplicate" k
  | .unexpected k => named "unexpected" k
  | .typeMismatch k => named "typeMismatch" k
  | .missing k => named "missing" k

def preview (p : Preview) : Json := .mkObj [("key", p.key), ("raw", p.raw)]

def call (c : Call) : Json :=
  .mkObj [("name", c.name), ("registered", c.registered), ("index", c.index),
    ("arguments", c.arguments), ("complete", c.complete), ("clean", c.clean),
    ("issues", .arr (c.issues.map issue)), ("preview", option preview c.preview)]

def output (o : Output) : Json :=
  .mkObj [("reasoning", o.reasoning), ("content", o.content), ("calls", .arr (o.calls.map call))]

def ids (j : Json) : Except String (Array TokenId) := do
  let a ← (← j.getObjVal? "tokens").getArr?
  a.mapM Glimmer.Json.getNat?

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
  | .str "user" => return .user
  | .str "observation" => return .observation
  | .str "eos" => return .eos
  | _ => throw "end must be eof, stop, length, cancelled, user, observation or eos"

structure Session where
  parser : Parser
  collected : Option Output

inductive Request where
  | batch (tools : Tools) (ids : Array TokenId) (reason : End)
  | grammar (ebnf : String)
  | mask (tools : Tools) (choices : List (Generation.Choice tools)) (ids : Array TokenId)
  | start (tools : Tools) (collect : Bool)
  | feed (ids : Array TokenId)
  | finish (reason : End)

/-- Validate the entire envelope before taking ownership of parser state. -/
def prepare (j : Json) : Except String Request := do
  let op ← ((j.getObjVal? "op").toOption.getD (.str "parse")).getStr?
  match op with
  | "parse" => return .batch (← tools j) (← ids j) (← ending j)
  | "grammar" =>
    if (j.getObjVal? "tokens").isOk then throw "use mask to check a prefix"
    return .grammar (Generation.ebnf (← Generation.choices (← tools j)))
  | "mask" =>
    let ts ← tools j
    return .mask ts (← Generation.choices ts) (← ids j)
  | "start" =>
    if (j.getObjVal? "tokens").isOk then throw "use feed after start"
    let keep ← ((j.getObjVal? "collect").toOption.getD (.bool true)).getBool?
    return .start (← tools j) keep
  | "feed" =>
    if (j.getObjVal? "end").isOk then throw "use finish after feed"
    return .feed (← ids j)
  | "finish" =>
    if (j.getObjVal? "tokens").isOk then throw "use feed for tokens before finish"
    return .finish (← ending j)
  | _ => throw "op must be parse, grammar, mask, start, feed or finish"

def streamed (o : Option Output) (q : Parser × Array Event) (final : Bool) :
    Option Session × Json :=
  let (p, es) := q
  let out := o.map (·.consume es)
  let extra := if final then out.toList.map (fun a => ("output", output a)) else []
  (some ⟨p, out⟩, .mkObj (("events", .arr (es.map event)) ::
    ("status", status p.status) :: extra))

def dispatch (v : Vocab) (s : Option Session) (r : Request) : Option Session × Json :=
  match r, s with
  | .grammar g, _ => (s, .mkObj [("ebnf", g)])
  | .mask _ cs ids, _ => Id.run do
    let qs := Generation.residuals cs v ids.toList
    if qs.isEmpty then return (s, .mkObj [("error", "invalid generation prefix")])
    let mut allowed := #[]
    for id in [:154856] do
      if Generation.permits v qs id then allowed := allowed.push (id : Json)
    return (s, .mkObj [("allowed", .arr allowed)])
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
  if let some path ← IO.getEnv "GLM53_VOCAB" then return path
  let file : System.FilePath := "data/glm53.bpe"
  if ← file.pathExists then return file
  let bin ← IO.appDir
  for base in [bin, bin / "..", bin / "../../.."] do
    if ← (base / file).pathExists then return base / file
  throw (IO.userError "cannot locate data/glm53.bpe, supply --vocab FILE")

def help : String :=
  "glm53 [--vocab FILE]\nRead one JSON request per line from stdin. Examples\n" ++
  "  {\"tokens\":[154842,14978,154820]}\n" ++
  "  {\"op\":\"start\",\"tools\":[],\"collect\":true}\n" ++
  "  {\"op\":\"feed\",\"tokens\":[154842,14978]}\n" ++
  "  {\"op\":\"finish\",\"end\":\"stop\"}\n" ++
  "Use grammar or mask for a single required string-argument call.\n" ++
  "See docs/GLM53.md for the event contract and completion checks."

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
    | .error msg => stdout.putStrLn (Glimmer.Json.mkObj [("error", msg)]).compress
    stdout.flush

end Glm53Cli

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["-h"] => IO.println Glm53Cli.help
  | [] => Glm53Cli.run (← Vocab.load (← Glm53Cli.defaultVocab))
  | ["--vocab", path] => Glm53Cli.run (← Vocab.load path)
  | _ => IO.eprintln Glm53Cli.help; return 2
  return 0
