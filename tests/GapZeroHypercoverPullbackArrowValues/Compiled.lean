import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The arrows of a pulled back covering family.
Regenerate the pin with

    lake exe leanify prepare tests/GapZeroHypercoverPullbackArrowValues/article.tex --lean tests/GapZeroHypercoverPullbackArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapZeroHypercoverPullbackArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapZeroHypercoverPullbackArrowValues "article.tex" "fnv1a64:e1d7116a456cd383" with GapZeroHypercoverPullbackArrowValues.vocabulary
