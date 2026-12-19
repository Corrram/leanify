import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCoxeterAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCoxeterAssembly/article.tex --lean tests/GapImagesOfCoxeterAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCoxeterAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCoxeterAssembly "article.tex" "fnv1a64:862927e4ce9f2bb8" with GapImagesOfCoxeterAssembly.vocabulary
