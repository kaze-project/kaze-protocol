import Glimmer.Parser
import Glimmer.Spec
import Glimmer.Proof.Termination
import Glimmer.Proof.Template
import Glimmer.Proof.Blocks
import Glimmer.Proof.Preview
import Glimmer.Proof.Decode
import Glimmer.Proof.Clean
import Glimmer.Proof.Bounds

/-!
The Glimmer 1.5 streaming parser, its finite-word specification and the
proofs connecting them. For production builds use `import Glimmer.Parser`.
-/
