import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Object recovery in a quotient category.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuotientCategoryObjectRecoveries/article.tex --lean tests/GapQuotientCategoryObjectRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuotientCategoryObjectRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuotientCategoryObjectRecoveries "article.tex" "fnv1a64:6411f79d6436060b" with GapQuotientCategoryObjectRecoveries.vocabulary
