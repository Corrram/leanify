import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality for module sheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafFunctorComparisons/article.tex --lean tests/GapSheafFunctorComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafFunctorComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafFunctorComparisons "article.tex" "fnv1a64:bce5eb345d7e38e4" with GapSheafFunctorComparisons.vocabulary
