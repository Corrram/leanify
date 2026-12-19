import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfPresheafDerivAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfPresheafDerivAssembly/article.tex --lean tests/GapImagesOfPresheafDerivAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfPresheafDerivAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfPresheafDerivAssembly "article.tex" "fnv1a64:8d8ced1d31dfcccd" with GapImagesOfPresheafDerivAssembly.vocabulary
