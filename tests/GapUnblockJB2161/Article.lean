import GapUnblockJB2161.Compiled
import Leanify.Readable
import Leanify.Library.TypesModel
import Leanify.Library.TypesConstructions

/-! # The claims of `article.tex` as Lean

For every claim `K`: `claimK`, `meaningfulK` and `obligationK`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics GapUnblockJB2161 "article.tex"
