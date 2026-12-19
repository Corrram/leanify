import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSpectralFiltrationAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSpectralFiltrationAssembly/article.tex --lean tests/GapImagesOfSpectralFiltrationAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSpectralFiltrationAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSpectralFiltrationAssembly "article.tex" "fnv1a64:8b6c299f3c07f913" with GapImagesOfSpectralFiltrationAssembly.vocabulary
