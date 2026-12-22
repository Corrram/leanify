import GapUnblockJB1941.Compiled
import Leanify.Readable
import Leanify.Library.TypesModel
import Leanify.Library.TypesConstructions

/-! # The claims of `article.tex` as Lean

For every claim `K`: `claimK`, `meaningfulK` and `obligationK`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics GapUnblockJB1941 "article.tex"
