import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfQuadraticCategoryAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfQuadraticCategoryAssembly/article.tex --lean tests/GapImagesOfQuadraticCategoryAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfQuadraticCategoryAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfQuadraticCategoryAssembly "article.tex" "fnv1a64:eae83e8219484005" with GapImagesOfQuadraticCategoryAssembly.vocabulary
