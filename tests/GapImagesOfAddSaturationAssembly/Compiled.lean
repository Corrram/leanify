import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAddSaturationAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAddSaturationAssembly/article.tex --lean tests/GapImagesOfAddSaturationAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAddSaturationAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAddSaturationAssembly "article.tex" "fnv1a64:a5de33e9739e54b6" with GapImagesOfAddSaturationAssembly.vocabulary
