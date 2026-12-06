import GapArithmetic4.Compiled
import Leanify.Readable
import Leanify.Library.ArithmeticModel
import Leanify.Library.CombinatoricsModel

/-! # The claims of `article.tex` as Lean

For every claim `K`: `claimK`, `meaningfulK` and `obligationK`; for the definition,
`wellDefined0`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics GapArithmetic4 "article.tex"
