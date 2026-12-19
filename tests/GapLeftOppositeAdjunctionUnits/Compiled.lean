import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit and counit under left opposite adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftOppositeAdjunctionUnits/article.tex --lean tests/GapLeftOppositeAdjunctionUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftOppositeAdjunctionUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftOppositeAdjunctionUnits "article.tex" "fnv1a64:0ecdf12363915bff" with GapLeftOppositeAdjunctionUnits.vocabulary
