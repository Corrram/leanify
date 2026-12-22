import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfHomogeneousModuleAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfHomogeneousModuleAssembly/article.tex --lean tests/GapImagesOfHomogeneousModuleAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfHomogeneousModuleAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfHomogeneousModuleAssembly "article.tex" "fnv1a64:cc85fe38df09052a" with GapImagesOfHomogeneousModuleAssembly.vocabulary
