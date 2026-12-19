import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Interchanging bifunctor arguments.
Regenerate the pin with

    lake exe leanify prepare tests/GapBifunctorCoordinateComparisons/article.tex --lean tests/GapBifunctorCoordinateComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBifunctorCoordinateComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBifunctorCoordinateComparisons "article.tex" "fnv1a64:8d2452202abdf79a" with GapBifunctorCoordinateComparisons.vocabulary
