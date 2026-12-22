import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfHopfAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfHopfAssembly/article.tex --lean tests/GapImagesOfHopfAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfHopfAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfHopfAssembly "article.tex" "fnv1a64:d0fc478c589d25b9" with GapImagesOfHopfAssembly.vocabulary
