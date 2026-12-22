import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Direct sums of representations.
Regenerate the pin with

    lake exe leanify prepare tests/GapDirectSumActions/article.tex --lean tests/GapDirectSumActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDirectSumActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDirectSumActions "article.tex" "fnv1a64:0a5d943c725950ac" with GapDirectSumActions.vocabulary
