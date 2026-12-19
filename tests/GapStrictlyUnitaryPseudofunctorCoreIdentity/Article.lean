import GapStrictlyUnitaryPseudofunctorCoreIdentity.Compiled
import Leanify.Readable
import Leanify.Library.TypesModel
import Leanify.Library.TypesConstructions

/-! # The claims of `article.tex` as Lean

For every claim `K`: `claimK`, `meaningfulK` and `obligationK`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics GapStrictlyUnitaryPseudofunctorCoreIdentity "article.tex"
