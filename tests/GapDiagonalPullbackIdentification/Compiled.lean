import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Computing a fiber product by the diagonal.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiagonalPullbackIdentification/article.tex --lean tests/GapDiagonalPullbackIdentification/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiagonalPullbackIdentification.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiagonalPullbackIdentification "article.tex" "fnv1a64:46806f4acd68e7de" with GapDiagonalPullbackIdentification.vocabulary
