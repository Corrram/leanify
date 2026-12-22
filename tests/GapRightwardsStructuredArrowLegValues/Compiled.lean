import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two legs of a rightward factorization through a square.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightwardsStructuredArrowLegValues/article.tex --lean tests/GapRightwardsStructuredArrowLegValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightwardsStructuredArrowLegValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightwardsStructuredArrowLegValues "article.tex" "fnv1a64:34ef290f58f339f6" with GapRightwardsStructuredArrowLegValues.vocabulary
