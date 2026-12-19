import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfNaturalRoundAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfNaturalRoundAssembly/article.tex --lean tests/GapImagesOfNaturalRoundAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfNaturalRoundAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfNaturalRoundAssembly "article.tex" "fnv1a64:2ab5b59803f66ceb" with GapImagesOfNaturalRoundAssembly.vocabulary
