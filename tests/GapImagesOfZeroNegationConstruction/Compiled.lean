import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfZeroNegationConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfZeroNegationConstruction/article.tex --lean tests/GapImagesOfZeroNegationConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfZeroNegationConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfZeroNegationConstruction "article.tex" "fnv1a64:ef1f5d030e22c27f" with GapImagesOfZeroNegationConstruction.vocabulary
