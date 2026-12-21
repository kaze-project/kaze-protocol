import DeepSeekChecks

def main (args : List String) : IO Unit := do
  match args with
  | [] => DeepSeekTests.run false
  | ["--all-cuts"] => DeepSeekTests.run true
  | _ => throw <| IO.userError "usage: deepseek_test [--all-cuts]"
