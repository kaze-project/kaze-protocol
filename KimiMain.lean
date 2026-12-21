import Kimi.Parser

/-! JSON Lines transport. All parsing of generated IDs is in Kimi.Parser. -/
open Kimi
open Glimmer (Json Kind)

namespace Kimi.Cli

def endName : End → String
  | .eom => "eom" | .eos => "eos" | .stop => "stop"
  | .length => "length" | .cancelled => "cancelled" | .eof => "eof"

def fault : Fault → String
  | .invalidToken _ => "invalidToken" | .invalidUtf8 => "invalidUtf8"
  | .incompleteUtf8 => "incompleteUtf8" | .invalidTag => "invalidTag"
  | .unexpectedControl => "unexpectedControl" | .unexpectedText => "unexpectedText"
  | .ambiguous => "ambiguous" | .incompleteTag => "incompleteTag"
  | .incompleteChannel => "incompleteChannel" | .incompleteTools => "incompleteTools"
  | .incompleteCall => "incompleteCall"

def modeName : Mode → String
  | .thinking => "thinking" | .response => "response" | .tagged => "tagged" | .auto => "auto"

def zone : Zone → String
  | .start m => modeName m | .insideMessage => "insideMessage"
  | .prefilledThink => "prefilledThink"
  | .think => "think" | .afterThink => "afterThink"
  | .response => "response" | .plain => "plain" | .afterResponse => "afterResponse"
  | .tools false => "beforeCall" | .tools true => "afterCall"
  | .call .empty => "inCall" | .call .fields => "afterArgument" | .call .json => "afterJson"
  | .argument => "argument" | .json => "json" | .afterTools => "afterTools"
  | .messageClosed => "messageClosed"

def option {A : Type} (f : A → Json) (x : Option A) := (x.map f).getD .null

def status (s : Status) : Json :=
  .mkObj [("zone", zone s.zone), ("terminal", s.terminal),
    ("reason", option (.str ∘ endName) s.reason), ("fault", option (.str ∘ fault) s.fault),
    ("invalidToken", match s.fault with | some (.invalidToken i) => (i : Json) | _ => .null),
    ("closed", s.closed), ("current", option (fun i => (i : Json)) s.current),
    ("tag", option (fun m => .str (if m == .opening then "open" else "close")) s.tag),
    ("heldChars", s.heldChars), ("heldBytes", s.heldBytes), ("unresolved", s.unresolved),
    ("messageClosed", s.zone == .messageClosed)]

def kind : Kind → String
  | .integer => "integer" | .number => "number" | .string => "string"
  | .object => "object" | .array => "array" | .boolean => "boolean" | .null => "null"

def source : Source → List (String × Json)
  | .field k ty => [("form", "field"), ("key", k), ("valueType", ty.name)]
  | .json => [("form", "json"), ("valueType", "object")]

def problem : Problem → Json
  | .duplicate k => .mkObj [("type", "duplicate"), ("key", k)]
  | .badValue src a =>
    .mkObj (("type", "badValue") :: ("actual", option (.str ∘ kind) a) :: source src)

def info (i : Nat) (x : CallInfo) : List (String × Json) :=
  [("name", x.name), ("registered", x.registered), ("wireIndex", option .str x.wireIndex),
   ("indexMatches", Call.indexMatches {index := i, info := x})]

def event (e : Event) : Json :=
  let indexed := fun (s : String) (i : Nat) (kvs : List (String × Json)) =>
    Json.mkObj (("type", s) :: ("index", i) :: ("arguments", e.arguments) :: kvs)
  match e with
  | .text ch s =>
    .mkObj [("type", "text"), ("channel", if ch == .reasoning then "reasoning" else "response"),
            ("text", s)]
  | .start i c => indexed "call" i (info i c)
  | .beginValue i src _ dup => indexed "value" i (("duplicate", dup) :: source src)
  | .data i _ s => indexed "data" i [("raw", s)]
  | .endValue i src a => indexed "endValue" i
    (("actual", option (.str ∘ kind) a) :: ("valid", src.ty.accepts a) :: source src)
  | .close i _ err => indexed "close" i [("complete", err.isNone), ("problem", option problem err)]
  | .seal n => .mkObj [("type", "blockClosed"), ("count", n)]

def call (o : Output) (c : Call) : Json :=
  .mkObj (("index", (c.index : Json)) :: ("arguments", c.arguments) ::
    ("closed", c.closed) :: ("complete", c.complete) :: ("problem", option problem c.problem) ::
    ("blockClosed", o.blockClosed c.index) :: ("candidate", c.candidate) :: info c.index c.info)

def output (o : Output) : Json :=
  .mkObj [("reasoning", o.reasoning), ("content", o.content),
          ("calls", .arr (o.calls.map (call o))), ("sealedCount", o.sealedCount)]

def tokens (j : Json) : Except String (Array TokenId) := do
  (← j.getArr?).mapM Json.getNat?

def input (j : Json) : Except String (Array TokenId) := do
  tokens (← j.getObjVal? "tokens")

def tools (j : Json) : Except String Tools := do
  match j.getObjValD "tools" with
  | .null => return []
  | t => Tools.fromJson t

def mode (v : Vocab) (j : Json) : Except String Mode := do
  match j.lookup "mode", j.lookup "thinking", j.lookup "prompt_tokens" with
  | none, none, none => return .thinking
  | none, some (.bool b), none => return if b then .thinking else .response
  | none, none, some prompt =>
    let some m := Mode.ofPrompt? v (← tokens prompt)
      | throw "prompt must end in an open think or response channel"
    return m
  | some (.str name), none, none =>
    match name with
    | "thinking" => return .thinking
    | "response" => return .response
    | "tagged" => return .tagged
    | "auto" => return .auto
    | _ => throw "mode must be thinking, response, tagged or auto"
  | _, _, _ => throw "use only one of mode, thinking (bool) or prompt_tokens"

def ending (j : Json) : Except String End := do
  match j.getObjValD "end" with
  | .null | .str "eof" => return .eof
  | .str "stop" => return .stop
  | .str "length" => return .length
  | .str "cancelled" => return .cancelled
  | .str "eom" => return .eom
  | .str "eos" => return .eos
  | _ => throw "end must be eof, stop, length, cancelled, eom or eos"

structure Session where
  parser : Parser
  collected : Option Output

inductive Request where
  | batch (tools : Tools) (m : Mode) (ids : Array TokenId) (reason : End)
  | start (tools : Tools) (m : Mode) (collect : Bool)
  | feed (ids : Array TokenId)
  | finish (reason : End)

def prepare (v : Vocab) (j : Json) : Except String Request := do
  let op ← ((j.lookup "op").getD (.str "parse")).getStr?
  match op with
  | "parse" => return .batch (← tools j) (← mode v j) (← input j) (← ending j)
  | "start" =>
    if (j.lookup "tokens").isSome then throw "use feed after start"
    let keep ← ((j.lookup "collect").getD (.bool true)).getBool?
    return .start (← tools j) (← mode v j) keep
  | "feed" =>
    if (j.lookup "end").isSome then throw "use finish after feed"
    return .feed (← input j)
  | "finish" =>
    if (j.lookup "tokens").isSome then throw "use feed before finish"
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
  | .batch ts m xs e, _ =>
    let result := parse v ts xs m e
    (s, .mkObj [("output", output result.output), ("status", status result.status)])
  | .start ts m keep, _ =>
    let p := Parser.new v ts m
    (some ⟨p, if keep then some {} else none⟩,
      .mkObj [("events", .arr #[]), ("status", status p.status)])
  | .feed xs, some ⟨p, o⟩ => streamed o (p.feed xs) false
  | .finish e, some ⟨p, o⟩ => streamed o (p.finish e) true
  | _, none => (none, .mkObj [("error", "start a turn first")])

def help : String :=
  "kimi [--vocab PATH/to/tiktoken.model]\nRead one JSON request per line. Examples\n" ++
  "  {\"tokens\":[22931,163588,12092,163589,163586],\"thinking\":false}\n" ++
  "  {\"op\":\"start\",\"tools\":[\"edit\"],\"mode\":\"thinking\"}\n" ++
  "  {\"op\":\"feed\",\"tokens\":[163588,39964,163589,163587,12092,163589,22931]}\n" ++
  "  {\"op\":\"finish\",\"end\":\"length\"}\nSee docs/KIMI.md."

def run (v : Vocab) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut state : Option Session := none
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    match (Json.parse line).bind (prepare v) with
    | .ok r =>
      let (next, response) := dispatch v state r
      state := next
      stdout.putStrLn response.compress
    | .error msg => stdout.putStrLn (Json.mkObj [("error", msg)]).compress
    stdout.flush

end Kimi.Cli

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["-h"] => IO.println Cli.help
  | [] => Cli.run (← Vocab.load (← Vocab.defaultPath))
  | ["--vocab", path] => Cli.run (← Vocab.load path)
  | _ => IO.eprintln Cli.help; return 2
  return 0
