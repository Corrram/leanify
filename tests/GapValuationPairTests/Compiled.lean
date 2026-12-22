import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing a valuation with an extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapValuationPairTests/article.tex --lean tests/GapValuationPairTests/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapValuationPairTests.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapValuationPairTests "article.tex" "fnv1a64:878d161e7370f605" with GapValuationPairTests.vocabulary
