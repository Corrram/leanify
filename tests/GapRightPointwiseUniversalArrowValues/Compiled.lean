import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal arrow of a pointwise right Kan extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightPointwiseUniversalArrowValues/article.tex --lean tests/GapRightPointwiseUniversalArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightPointwiseUniversalArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightPointwiseUniversalArrowValues "article.tex" "fnv1a64:a4843ab829d5cf9d" with GapRightPointwiseUniversalArrowValues.vocabulary
