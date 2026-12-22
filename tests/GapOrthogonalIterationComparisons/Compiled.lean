import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Successor map in the transfinite orthogonal reflection.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrthogonalIterationComparisons/article.tex --lean tests/GapOrthogonalIterationComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrthogonalIterationComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrthogonalIterationComparisons "article.tex" "fnv1a64:1691af343a87b340" with GapOrthogonalIterationComparisons.vocabulary
