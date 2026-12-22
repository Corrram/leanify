import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the free category composition comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeQuiverCompositionValues/article.tex --lean tests/GapFreeQuiverCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeQuiverCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeQuiverCompositionValues "article.tex" "fnv1a64:abe7b77867a95159" with GapFreeQuiverCompositionValues.vocabulary
