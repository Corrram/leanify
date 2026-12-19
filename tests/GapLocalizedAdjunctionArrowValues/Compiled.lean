import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit and counit of a localized adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizedAdjunctionArrowValues/article.tex --lean tests/GapLocalizedAdjunctionArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizedAdjunctionArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizedAdjunctionArrowValues "article.tex" "fnv1a64:fcece6f3017d0c70" with GapLocalizedAdjunctionArrowValues.vocabulary
