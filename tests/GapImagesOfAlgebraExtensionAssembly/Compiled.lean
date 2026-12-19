import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAlgebraExtensionAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAlgebraExtensionAssembly/article.tex --lean tests/GapImagesOfAlgebraExtensionAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAlgebraExtensionAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAlgebraExtensionAssembly "article.tex" "fnv1a64:8535cf54a47a94e4" with GapImagesOfAlgebraExtensionAssembly.vocabulary
