import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Strict factorizations and universal comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenComparisons/article.tex --lean tests/GapChosenComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenComparisons "article.tex" "fnv1a64:99104f7eb3d5a6e3" with GapChosenComparisons.vocabulary
