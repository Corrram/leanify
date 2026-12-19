import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensoring two arrows by composing their whiskerings.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorArrowFactorization/article.tex --lean tests/GapTensorArrowFactorization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorArrowFactorization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorArrowFactorization "article.tex" "fnv1a64:33f5d0152113bf7c" with GapTensorArrowFactorization.vocabulary
