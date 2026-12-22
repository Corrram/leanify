import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfOrderedRoundAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfOrderedRoundAssembly/article.tex --lean tests/GapImagesOfOrderedRoundAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfOrderedRoundAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfOrderedRoundAssembly "article.tex" "fnv1a64:45e90e12a3c410b7" with GapImagesOfOrderedRoundAssembly.vocabulary
