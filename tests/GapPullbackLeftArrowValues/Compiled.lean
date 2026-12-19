import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The domain map in the first variable of a Leibniz pullback.
Regenerate the pin with

    lake exe leanify prepare tests/GapPullbackLeftArrowValues/article.tex --lean tests/GapPullbackLeftArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPullbackLeftArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPullbackLeftArrowValues "article.tex" "fnv1a64:b6ae38ec367c1d77" with GapPullbackLeftArrowValues.vocabulary
