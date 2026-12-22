import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfMoritaAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfMoritaAssembly/article.tex --lean tests/GapImagesOfMoritaAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfMoritaAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfMoritaAssembly "article.tex" "fnv1a64:509486f9dbb5e991" with GapImagesOfMoritaAssembly.vocabulary
