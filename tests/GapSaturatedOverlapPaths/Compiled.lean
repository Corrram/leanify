import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Overlaps in a saturated family.
Regenerate the pin with

    lake exe leanify prepare tests/GapSaturatedOverlapPaths/article.tex --lean tests/GapSaturatedOverlapPaths/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSaturatedOverlapPaths.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSaturatedOverlapPaths "article.tex" "fnv1a64:198f5affabfc6bd4" with GapSaturatedOverlapPaths.vocabulary
