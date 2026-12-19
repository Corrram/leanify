import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A colimit cofan for the direct image of a graded object.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradingCofanComparisons/article.tex --lean tests/GapGradingCofanComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradingCofanComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradingCofanComparisons "article.tex" "fnv1a64:b62344ae225b5c93" with GapGradingCofanComparisons.vocabulary
