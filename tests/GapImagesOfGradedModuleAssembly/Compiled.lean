import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfGradedModuleAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfGradedModuleAssembly/article.tex --lean tests/GapImagesOfGradedModuleAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfGradedModuleAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfGradedModuleAssembly "article.tex" "fnv1a64:dd346fc1fa9d65dd" with GapImagesOfGradedModuleAssembly.vocabulary
