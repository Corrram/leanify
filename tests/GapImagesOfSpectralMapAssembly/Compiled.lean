import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSpectralMapAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSpectralMapAssembly/article.tex --lean tests/GapImagesOfSpectralMapAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSpectralMapAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSpectralMapAssembly "article.tex" "fnv1a64:ed59f52223e827fc" with GapImagesOfSpectralMapAssembly.vocabulary
