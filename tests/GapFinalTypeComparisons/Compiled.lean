import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Precomposition of type-valued functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapFinalTypeComparisons/article.tex --lean tests/GapFinalTypeComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFinalTypeComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFinalTypeComparisons "article.tex" "fnv1a64:c7321348c0c7b6a6" with GapFinalTypeComparisons.vocabulary
