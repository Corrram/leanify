import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfQuadraticAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfQuadraticAssembly/article.tex --lean tests/GapImagesOfQuadraticAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfQuadraticAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfQuadraticAssembly "article.tex" "fnv1a64:d709401b2f9bcd21" with GapImagesOfQuadraticAssembly.vocabulary
