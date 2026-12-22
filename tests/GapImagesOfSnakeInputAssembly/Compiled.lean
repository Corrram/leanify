import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSnakeInputAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSnakeInputAssembly/article.tex --lean tests/GapImagesOfSnakeInputAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSnakeInputAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSnakeInputAssembly "article.tex" "fnv1a64:3af22f9ba2e97d58" with GapImagesOfSnakeInputAssembly.vocabulary
