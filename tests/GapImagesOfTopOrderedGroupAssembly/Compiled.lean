import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfTopOrderedGroupAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfTopOrderedGroupAssembly/article.tex --lean tests/GapImagesOfTopOrderedGroupAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfTopOrderedGroupAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfTopOrderedGroupAssembly "article.tex" "fnv1a64:77ca5ccbb04b0cb0" with GapImagesOfTopOrderedGroupAssembly.vocabulary
