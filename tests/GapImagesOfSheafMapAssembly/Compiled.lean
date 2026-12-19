import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSheafMapAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSheafMapAssembly/article.tex --lean tests/GapImagesOfSheafMapAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSheafMapAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSheafMapAssembly "article.tex" "fnv1a64:04511e2a6dd956e2" with GapImagesOfSheafMapAssembly.vocabulary
