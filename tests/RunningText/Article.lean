import RunningText.Compiled
import Leanify.Readable
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as Lean

A letter that the running text binds is a variable of every result after it that uses the
letter, to the end of its section or of the article: the claim of such a result has the
binder as its first hypothesis. For every claim `K`: `claimK`, `meaningfulK` and
`obligationK`. `RunningText/Statements.lean` compares each statement with the one written
by hand. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics RunningText "article.tex"
