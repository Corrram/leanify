import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring a pullback through a diagonal.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiagonalPullbackMaps/article.tex --lean tests/GapDiagonalPullbackMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiagonalPullbackMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiagonalPullbackMaps "article.tex" "fnv1a64:454eb0b5abb982ee" with GapDiagonalPullbackMaps.vocabulary
