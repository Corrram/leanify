import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coboundaries as cocycles.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupCoboundaryInclusions/article.tex --lean tests/GapGroupCoboundaryInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupCoboundaryInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupCoboundaryInclusions "article.tex" "fnv1a64:57b3411ea825b363" with GapGroupCoboundaryInclusions.vocabulary
