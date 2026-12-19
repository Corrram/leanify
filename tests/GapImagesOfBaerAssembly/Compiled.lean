import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfBaerAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfBaerAssembly/article.tex --lean tests/GapImagesOfBaerAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfBaerAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfBaerAssembly "article.tex" "fnv1a64:387b686a5a50887e" with GapImagesOfBaerAssembly.vocabulary
