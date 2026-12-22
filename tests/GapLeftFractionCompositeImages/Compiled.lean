import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The composite of arrows represented by ordinary maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftFractionCompositeImages/article.tex --lean tests/GapLeftFractionCompositeImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftFractionCompositeImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftFractionCompositeImages "article.tex" "fnv1a64:e4aeec1a310ea25b" with GapLeftFractionCompositeImages.vocabulary
