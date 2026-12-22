import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two constructions of the bifunctor comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapBifunctorLimitComparisons/article.tex --lean tests/GapBifunctorLimitComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBifunctorLimitComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBifunctorLimitComparisons "article.tex" "fnv1a64:2661df4d0e750092" with GapBifunctorLimitComparisons.vocabulary
