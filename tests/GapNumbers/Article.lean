import GapNumbers.Compiled
import Leanify.Readable
import Leanify.Library.ComplexModel
import Leanify.Library.CombinatoricsModel
import Leanify.Library.ArithmeticModel
import Leanify.Library.SpecialModel
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Artanh

/-! # The claims of `article.tex` as Lean

For every claim `K`: `claimK`, `meaningfulK` and `obligationK`; for the definition,
`wellDefined0`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics GapNumbers "article.tex"
