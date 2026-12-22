import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit of the free category adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuiverFreeAdjunctionValues/article.tex --lean tests/GapQuiverFreeAdjunctionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuiverFreeAdjunctionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuiverFreeAdjunctionValues "article.tex" "fnv1a64:c523a00b526ece9e" with GapQuiverFreeAdjunctionValues.vocabulary
