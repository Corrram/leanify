import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfValuativeRelationAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfValuativeRelationAssembly/article.tex --lean tests/GapImagesOfValuativeRelationAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfValuativeRelationAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfValuativeRelationAssembly "article.tex" "fnv1a64:7f4079f432785f9c" with GapImagesOfValuativeRelationAssembly.vocabulary
