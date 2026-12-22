import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Diagonal maps and constant bundles.
Regenerate the pin with

    lake exe leanify prepare tests/GapPullbackDiagonalCoordinates/article.tex --lean tests/GapPullbackDiagonalCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPullbackDiagonalCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPullbackDiagonalCoordinates "article.tex" "fnv1a64:6c24adaed7635c49" with GapPullbackDiagonalCoordinates.vocabulary
