import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfDifferentialConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfDifferentialConstruction/article.tex --lean tests/GapImagesOfDifferentialConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfDifferentialConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfDifferentialConstruction "article.tex" "fnv1a64:3cd3b476904ee823" with GapImagesOfDifferentialConstruction.vocabulary
