import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Exchange for bimodule whiskering.
Regenerate the pin with

    lake exe leanify prepare tests/GapBimoduleWhiskeringSquares/article.tex --lean tests/GapBimoduleWhiskeringSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBimoduleWhiskeringSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBimoduleWhiskeringSquares "article.tex" "fnv1a64:d35708edd05791ca" with GapBimoduleWhiskeringSquares.vocabulary
