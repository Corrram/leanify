import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Diagonal tests over an affine target.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineDiagonalTests/article.tex --lean tests/GapAffineDiagonalTests/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineDiagonalTests.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineDiagonalTests "article.tex" "fnv1a64:6f84946d40a29f99" with GapAffineDiagonalTests.vocabulary
