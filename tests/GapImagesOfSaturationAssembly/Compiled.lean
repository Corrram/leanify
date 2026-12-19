import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSaturationAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSaturationAssembly/article.tex --lean tests/GapImagesOfSaturationAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSaturationAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSaturationAssembly "article.tex" "fnv1a64:4387460fdf0067aa" with GapImagesOfSaturationAssembly.vocabulary
