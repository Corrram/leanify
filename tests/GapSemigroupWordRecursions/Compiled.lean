import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Nonempty word evaluations.
Regenerate the pin with

    lake exe leanify prepare tests/GapSemigroupWordRecursions/article.tex --lean tests/GapSemigroupWordRecursions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSemigroupWordRecursions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSemigroupWordRecursions "article.tex" "fnv1a64:726c9d851a01d82f" with GapSemigroupWordRecursions.vocabulary
