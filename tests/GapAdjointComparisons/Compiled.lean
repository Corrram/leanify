import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Units and counits.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjointComparisons/article.tex --lean tests/GapAdjointComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjointComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjointComparisons "article.tex" "fnv1a64:849cb53e23717e5f" with GapAdjointComparisons.vocabulary
