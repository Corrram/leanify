import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAmalgamTailAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAmalgamTailAssembly/article.tex --lean tests/GapImagesOfAmalgamTailAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAmalgamTailAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAmalgamTailAssembly "article.tex" "fnv1a64:1448aeee09bdc774" with GapImagesOfAmalgamTailAssembly.vocabulary
