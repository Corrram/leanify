import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfExtensionComparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfExtensionComparison/article.tex --lean tests/GapImagesOfExtensionComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfExtensionComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfExtensionComparison "article.tex" "fnv1a64:2649106bbd1be6f6" with GapImagesOfExtensionComparison.vocabulary
