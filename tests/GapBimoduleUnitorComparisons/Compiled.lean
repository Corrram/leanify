import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing left and right regular tensor products of a bimodule.
Regenerate the pin with

    lake exe leanify prepare tests/GapBimoduleUnitorComparisons/article.tex --lean tests/GapBimoduleUnitorComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBimoduleUnitorComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBimoduleUnitorComparisons "article.tex" "fnv1a64:c37bc48ae3d142dc" with GapBimoduleUnitorComparisons.vocabulary
