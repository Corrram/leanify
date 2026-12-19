import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery under the Kleisli adjunction comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapKleisliTriangleRecoveryValues/article.tex --lean tests/GapKleisliTriangleRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKleisliTriangleRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKleisliTriangleRecoveryValues "article.tex" "fnv1a64:47d0a52aa7e2ea02" with GapKleisliTriangleRecoveryValues.vocabulary
