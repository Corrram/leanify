import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images in the arrow category.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianArrowImages/article.tex --lean tests/GapAbelianArrowImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianArrowImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianArrowImages "article.tex" "fnv1a64:c646d0cce6d2cec2" with GapAbelianArrowImages.vocabulary
