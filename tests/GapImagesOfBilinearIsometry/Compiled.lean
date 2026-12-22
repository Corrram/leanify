import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfBilinearIsometry.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfBilinearIsometry/article.tex --lean tests/GapImagesOfBilinearIsometry/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfBilinearIsometry.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfBilinearIsometry "article.tex" "fnv1a64:8ecad025d71d16ca" with GapImagesOfBilinearIsometry.vocabulary
