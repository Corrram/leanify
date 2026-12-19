import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfMultiplicativeTorsorConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfMultiplicativeTorsorConstruction/article.tex --lean tests/GapImagesOfMultiplicativeTorsorConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfMultiplicativeTorsorConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfMultiplicativeTorsorConstruction "article.tex" "fnv1a64:6c5e8d4f9044a5ff" with GapImagesOfMultiplicativeTorsorConstruction.vocabulary
