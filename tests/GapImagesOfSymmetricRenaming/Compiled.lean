import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSymmetricRenaming.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSymmetricRenaming/article.tex --lean tests/GapImagesOfSymmetricRenaming/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSymmetricRenaming.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSymmetricRenaming "article.tex" "fnv1a64:56d2d8ba846aa047" with GapImagesOfSymmetricRenaming.vocabulary
