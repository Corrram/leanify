import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCliffordEvenAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCliffordEvenAssembly/article.tex --lean tests/GapImagesOfCliffordEvenAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCliffordEvenAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCliffordEvenAssembly "article.tex" "fnv1a64:e62f70e7c3dbd638" with GapImagesOfCliffordEvenAssembly.vocabulary
