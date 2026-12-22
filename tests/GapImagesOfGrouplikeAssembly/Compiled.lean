import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfGrouplikeAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfGrouplikeAssembly/article.tex --lean tests/GapImagesOfGrouplikeAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfGrouplikeAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfGrouplikeAssembly "article.tex" "fnv1a64:d97386fae0dc4de1" with GapImagesOfGrouplikeAssembly.vocabulary
