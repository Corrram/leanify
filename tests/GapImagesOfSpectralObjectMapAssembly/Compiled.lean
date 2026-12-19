import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSpectralObjectMapAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSpectralObjectMapAssembly/article.tex --lean tests/GapImagesOfSpectralObjectMapAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSpectralObjectMapAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSpectralObjectMapAssembly "article.tex" "fnv1a64:5d13912da460e837" with GapImagesOfSpectralObjectMapAssembly.vocabulary
