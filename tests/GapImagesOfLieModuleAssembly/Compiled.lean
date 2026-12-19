import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfLieModuleAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfLieModuleAssembly/article.tex --lean tests/GapImagesOfLieModuleAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfLieModuleAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfLieModuleAssembly "article.tex" "fnv1a64:5dd77dc83881ad66" with GapImagesOfLieModuleAssembly.vocabulary
