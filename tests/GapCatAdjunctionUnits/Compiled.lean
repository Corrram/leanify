import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Unit components of adjunctions in the bicategory of categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatAdjunctionUnits/article.tex --lean tests/GapCatAdjunctionUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatAdjunctionUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatAdjunctionUnits "article.tex" "fnv1a64:7f984feaf0210ce2" with GapCatAdjunctionUnits.vocabulary
