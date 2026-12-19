import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfLieExtensionAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfLieExtensionAssembly/article.tex --lean tests/GapImagesOfLieExtensionAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfLieExtensionAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfLieExtensionAssembly "article.tex" "fnv1a64:9e3b1532c4535bf6" with GapImagesOfLieExtensionAssembly.vocabulary
