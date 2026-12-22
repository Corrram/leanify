import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCoalgebraDecomposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCoalgebraDecomposition/article.tex --lean tests/GapImagesOfCoalgebraDecomposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCoalgebraDecomposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCoalgebraDecomposition "article.tex" "fnv1a64:5193157b78c21909" with GapImagesOfCoalgebraDecomposition.vocabulary
