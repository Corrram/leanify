import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A factorization through a member of a hypercover by objects in the image.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseHypercoverFactorization/article.tex --lean tests/GapDenseHypercoverFactorization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseHypercoverFactorization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseHypercoverFactorization "article.tex" "fnv1a64:a41d79d1bd863725" with GapDenseHypercoverFactorization.vocabulary
