import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A strict morphism gives a pullback on each filtration step.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictFilteredSquares/article.tex --lean tests/GapStrictFilteredSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictFilteredSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictFilteredSquares "article.tex" "fnv1a64:82b55c45ff1a2bfe" with GapStrictFilteredSquares.vocabulary
