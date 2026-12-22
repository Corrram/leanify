import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfPivotAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfPivotAssembly/article.tex --lean tests/GapImagesOfPivotAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfPivotAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfPivotAssembly "article.tex" "fnv1a64:734393fe4be27276" with GapImagesOfPivotAssembly.vocabulary
