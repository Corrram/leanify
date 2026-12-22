import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The canonical oplax comparison at an actual composite.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxCompositionComparisons/article.tex --lean tests/GapOplaxCompositionComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxCompositionComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxCompositionComparisons "article.tex" "fnv1a64:cab193ca0dc9ad97" with GapOplaxCompositionComparisons.vocabulary
