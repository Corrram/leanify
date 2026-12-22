import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfModulePresentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfModulePresentation/article.tex --lean tests/GapImagesOfModulePresentation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfModulePresentation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfModulePresentation "article.tex" "fnv1a64:1ed3f7397f63ed15" with GapImagesOfModulePresentation.vocabulary
