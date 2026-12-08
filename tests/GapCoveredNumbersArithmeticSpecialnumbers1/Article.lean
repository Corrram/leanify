import GapCoveredNumbersArithmeticSpecialnumbers1.Compiled
import Leanify.Readable
import Leanify.Library.ArithmeticModel
import Leanify.Library.CombinatoricsModel
import Leanify.Library.ComplexModel
import Leanify.Library.CongruencesModel
import Leanify.Library.SpecialModel
import Leanify.Library.TorusModel

/-! # The claims of `article.tex` as Lean

For every claim `K`: `claimK`, `meaningfulK` and `obligationK`; for the definition,
`wellDefined0`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics GapCoveredNumbersArithmeticSpecialnumbers1 "article.tex"
