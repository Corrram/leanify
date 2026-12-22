import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Counting steps from either end.
Regenerate the pin with

    lake exe leanify prepare tests/GapTwoSidedSeriesCounts/article.tex --lean tests/GapTwoSidedSeriesCounts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTwoSidedSeriesCounts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTwoSidedSeriesCounts "article.tex" "fnv1a64:7161797cb53efed1" with GapTwoSidedSeriesCounts.vocabulary
