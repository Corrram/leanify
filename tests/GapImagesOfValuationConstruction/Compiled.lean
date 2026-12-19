import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfValuationConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfValuationConstruction/article.tex --lean tests/GapImagesOfValuationConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfValuationConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfValuationConstruction "article.tex" "fnv1a64:9bc8958834347602" with GapImagesOfValuationConstruction.vocabulary
