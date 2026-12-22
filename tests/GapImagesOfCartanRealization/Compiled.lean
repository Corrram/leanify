import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCartanRealization.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCartanRealization/article.tex --lean tests/GapImagesOfCartanRealization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCartanRealization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCartanRealization "article.tex" "fnv1a64:d770206a0677afe1" with GapImagesOfCartanRealization.vocabulary
