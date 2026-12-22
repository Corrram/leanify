import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Structural maps of a strong monoidal functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrongComparisons/article.tex --lean tests/GapStrongComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrongComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrongComparisons "article.tex" "fnv1a64:9417352d1f41de3a" with GapStrongComparisons.vocabulary
