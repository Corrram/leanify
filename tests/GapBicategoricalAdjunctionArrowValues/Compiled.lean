import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left and right arrows of a bicategorical adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoricalAdjunctionArrowValues/article.tex --lean tests/GapBicategoricalAdjunctionArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoricalAdjunctionArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoricalAdjunctionArrowValues "article.tex" "fnv1a64:d0f6f8aa567fcc6e" with GapBicategoricalAdjunctionArrowValues.vocabulary
