import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transfinite compositions of morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransfiniteShapes/article.tex --lean tests/GapTransfiniteShapes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransfiniteShapes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransfiniteShapes "article.tex" "fnv1a64:168fa502ef802a71" with GapTransfiniteShapes.vocabulary
