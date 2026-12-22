import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfStarWithoutUnit.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfStarWithoutUnit/article.tex --lean tests/GapImagesOfStarWithoutUnit/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfStarWithoutUnit.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfStarWithoutUnit "article.tex" "fnv1a64:ecd29a8ac80e8806" with GapImagesOfStarWithoutUnit.vocabulary
