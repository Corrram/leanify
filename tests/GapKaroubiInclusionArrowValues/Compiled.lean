import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The additive inclusion of arrows between idempotents.
Regenerate the pin with

    lake exe leanify prepare tests/GapKaroubiInclusionArrowValues/article.tex --lean tests/GapKaroubiInclusionArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKaroubiInclusionArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKaroubiInclusionArrowValues "article.tex" "fnv1a64:a6b508ff633f9ad1" with GapKaroubiInclusionArrowValues.vocabulary
