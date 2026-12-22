import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfPositiveAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfPositiveAssembly/article.tex --lean tests/GapImagesOfPositiveAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfPositiveAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfPositiveAssembly "article.tex" "fnv1a64:1ac228e820172a6f" with GapImagesOfPositiveAssembly.vocabulary
