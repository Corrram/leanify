import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAbsorbingSemigroupConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAbsorbingSemigroupConstruction/article.tex --lean tests/GapImagesOfAbsorbingSemigroupConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAbsorbingSemigroupConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAbsorbingSemigroupConstruction "article.tex" "fnv1a64:091ec73da9936fe2" with GapImagesOfAbsorbingSemigroupConstruction.vocabulary
