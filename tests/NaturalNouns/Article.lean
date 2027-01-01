import NaturalNouns.Compiled
import Leanify.Readable
import Leanify.Library.TopologyModel
import Leanify.Library.PolynomialsModel
import Leanify.Library.GraphsModel
import Leanify.Library.RandomVariablesModel
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as Lean

For every claim `K`: `claimK` (what the sentence says), `meaningfulK` (every term in it is defined)
and `obligationK` (its premises imply both). Each is tied to the compiled document by a
kernel-checked `rfl` theorem. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics NaturalNouns "article.tex"
