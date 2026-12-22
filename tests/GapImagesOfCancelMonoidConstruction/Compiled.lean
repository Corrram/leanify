import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCancelMonoidConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCancelMonoidConstruction/article.tex --lean tests/GapImagesOfCancelMonoidConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCancelMonoidConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCancelMonoidConstruction "article.tex" "fnv1a64:3047997723e13c01" with GapImagesOfCancelMonoidConstruction.vocabulary
