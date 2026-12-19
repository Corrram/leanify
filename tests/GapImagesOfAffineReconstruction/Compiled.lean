import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAffineReconstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAffineReconstruction/article.tex --lean tests/GapImagesOfAffineReconstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAffineReconstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAffineReconstruction "article.tex" "fnv1a64:56d1c87069650a2a" with GapImagesOfAffineReconstruction.vocabulary
