import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfUnitalShelfAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfUnitalShelfAssembly/article.tex --lean tests/GapImagesOfUnitalShelfAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfUnitalShelfAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfUnitalShelfAssembly "article.tex" "fnv1a64:ac9c26ca1c7f8d2e" with GapImagesOfUnitalShelfAssembly.vocabulary
