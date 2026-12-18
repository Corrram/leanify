import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Commuting triangles.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniversalComparisons/article.tex --lean tests/GapUniversalComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniversalComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniversalComparisons "article.tex" "fnv1a64:8e27a751103db02c" with GapUniversalComparisons.vocabulary
