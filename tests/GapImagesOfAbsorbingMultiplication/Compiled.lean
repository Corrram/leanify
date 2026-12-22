import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAbsorbingMultiplication.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAbsorbingMultiplication/article.tex --lean tests/GapImagesOfAbsorbingMultiplication/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAbsorbingMultiplication.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAbsorbingMultiplication "article.tex" "fnv1a64:b410d74511ca03b4" with GapImagesOfAbsorbingMultiplication.vocabulary
