import DeepSeek.Spec

/-!
Positive specification for canonical, unambiguous assistant continuations.
`Message.render` constructs the protocol independently of the parser.
Arguments contain attributed wire atoms so a literal BPE spelling of a
marker is distinguishable from one containing the dedicated DSML token.
-/
namespace DeepSeek.Spec.Template

def lf : Word := [.char '\n']
def opening (s : String) : Word := [.char '<', .marker .dsml] ++ letters s ++ [.char '>']
def closing (s : String) : Word := [.char '<', .char '/', .marker .dsml] ++ letters s ++ [.char '>']

structure Argument where
  key : String
  string : Bool
  value : Word
  deriving Inhabited, Repr

namespace Argument

def label (a : Argument) : String :=
  " parameter name=\"" ++ a.key ++ (if a.string then "\" string=\"true\"" else "\" string=\"false\"")

def render (a : Argument) : Word := opening a.label ++ (a.value ++ closing " parameter") ++ lf

def json (a : Argument) : String :=
  Glimmer.JsonText.quote a.key ++ ": " ++
    if a.string then Glimmer.JsonText.quote (spell a.value) else spell a.value

def toParameter (a : Argument) : Parameter :=
  ⟨a.key, if a.string then .string else .json, spell a.value⟩

/-- A sufficient unambiguous subset. A string may contain arbitrary
Unicode, including special tokens, except its actual closing delimiter. -/
def Valid (a : Argument) : Prop :=
  '>' ∉ a.key.toList ∧ ¬ closing " parameter" <:+: a.value ∧
  (a.string = false → (Glimmer.JsonText.classify (spell a.value)).isSome = true)

end Argument

structure Use where
  name : String
  args : List Argument
  deriving Inhabited, Repr

namespace Use

def label (u : Use) : String := " invoke name=\"" ++ u.name ++ "\""

def render (u : Use) : Word :=
  opening u.label ++ lf ++ (if u.args.isEmpty then lf else u.args.flatMap Argument.render) ++
    closing " invoke" ++ lf

def json (u : Use) : String :=
  "{" ++ String.intercalate ", " (u.args.map Argument.json) ++ "}"

def toInvocation (u : Use) : Invocation := ⟨u.name, u.args.map Argument.toParameter⟩

structure Valid (u : Use) : Prop where
  nonempty : u.name ≠ ""
  safeName : '>' ∉ u.name.toList
  distinct : (u.args.map Argument.key).Nodup
  fields : ∀ a ∈ u.args, a.Valid

end Use

structure Message where
  reasoning : String := ""
  content : String := ""
  calls : List Use := []
  deriving Repr, Inhabited

namespace Message

def privateText (msg : Message) : Mode → String
  | .thinking => msg.reasoning
  | .chat => ""

def initial (msg : Message) : Mode → Word
  | .thinking => letters msg.reasoning ++ [.marker .endThink]
  | .chat => []

def block : List Use → Word
  | [] => []
  | u :: us =>
    (lf ++ lf ++ opening " calls") ++ lf ++ (u :: us).flatMap Use.render ++ closing " calls"

def render (msg : Message) (m : Mode) : Word :=
  msg.initial m ++ (letters msg.content ++ block msg.calls)

def Valid (msg : Message) : Prop := ∀ u ∈ msg.calls, u.Valid

/-- Observable contract, expressed directly in terms of the source message.
No writer state, grammar transitions, or event replay occur here. -/
structure Published (msg : Message) (m : Mode) (r : End) (y : Result) : Prop where
  reasoning : y.output.reasoning = msg.privateText m
  content : y.output.content = msg.content
  count : y.output.calls.size = msg.calls.length
  closed : y.status.closed = msg.calls.length
  sealedCount : y.output.sealedCount = msg.calls.length
  call : ∀ i u, msg.calls[i]? = some u → ∃ c, y.output.calls[i]? = some c ∧
    c.index = i ∧ c.info.qualifiedName = u.name ∧ c.arguments = u.json ∧
    c.complete = true ∧ c.preview = none ∧ y.output.blockClosed i = true
  current : y.status.current = none
  terminal : y.status.terminal = true
  reason : y.status.reason = some r
  fault : y.status.fault = none
  heldAtoms : y.status.heldAtoms = 0
  heldBytes : y.status.heldBytes = 0

/-- The contract for a live prefix, including prefixes in the middle
of a UTF-8 character, a tag, a quoted string or a JSON value. -/
structure PublishedPrefix (msg : Message) (m : Mode) (y : Result) : Prop where
  reasoning : y.output.reasoning.toList <+: (msg.privateText m).toList
  content : y.output.content.toList <+: msg.content.toList
  count : y.output.calls.size ≤ msg.calls.length
  calls : ∀ (i : Nat) (c : Call), y.output.calls[i]? = some c → ∃ u : Use, msg.calls[i]? = some u ∧
    c.index = i ∧ c.info.qualifiedName = u.name ∧ c.arguments.toList <+: u.json.toList ∧
    (c.closed = true → c.arguments = u.json ∧ c.complete = true)

end Message

/-- Byte-level contract. No assumption about the BPE division inside strings. -/
def encode : Atom → List Octet
  | .char c => ordinary (String.singleton c)
  | .marker m => [.marker m]

def wire (msg : Message) (m : Mode) (r : End) : List Octet :=
  (msg.render m).flatMap encode ++ [.finish r]

end DeepSeek.Spec.Template
