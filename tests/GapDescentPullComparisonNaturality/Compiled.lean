import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of pullback for canonical descent data.
Regenerate the pin with

    lake exe leanify prepare tests/GapDescentPullComparisonNaturality/article.tex --lean tests/GapDescentPullComparisonNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDescentPullComparisonNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDescentPullComparisonNaturality "article.tex" "fnv1a64:90dfe9f23207cb1a" with GapDescentPullComparisonNaturality.vocabulary
