import GapUnblockJB1194.Compiled
import Leanify.Readable
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as Lean

For every claim `K`: `claimK`, `meaningfulK` and `obligationK`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics GapUnblockJB1194 "article.tex"
