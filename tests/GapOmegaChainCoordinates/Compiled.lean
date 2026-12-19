import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinates of increasing chains.
Regenerate the pin with

    lake exe leanify prepare tests/GapOmegaChainCoordinates/article.tex --lean tests/GapOmegaChainCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOmegaChainCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOmegaChainCoordinates "article.tex" "fnv1a64:8120728e6bc3dd1b" with GapOmegaChainCoordinates.vocabulary
