import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting a right whiskered enriched transformation.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightWhiskeredEnrichedTransformations/article.tex --lean tests/GapRightWhiskeredEnrichedTransformations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightWhiskeredEnrichedTransformations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightWhiskeredEnrichedTransformations "article.tex" "fnv1a64:31a6818d0566acde" with GapRightWhiskeredEnrichedTransformations.vocabulary
