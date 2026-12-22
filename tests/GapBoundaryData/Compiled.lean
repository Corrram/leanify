import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Dyck steps and compositions.
Regenerate the pin with

    lake exe leanify prepare tests/GapBoundaryData/article.tex --lean tests/GapBoundaryData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBoundaryData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBoundaryData "article.tex" "fnv1a64:ba44cbc1d0a8195b" with GapBoundaryData.vocabulary
