import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Precomposing an arrow of a cover.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoverArrowPrecomposition/article.tex --lean tests/GapCoverArrowPrecomposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoverArrowPrecomposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoverArrowPrecomposition "article.tex" "fnv1a64:91c3ed3d3dab2301" with GapCoverArrowPrecomposition.vocabulary
