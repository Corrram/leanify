import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfIntegralPowerAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfIntegralPowerAssembly/article.tex --lean tests/GapImagesOfIntegralPowerAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfIntegralPowerAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfIntegralPowerAssembly "article.tex" "fnv1a64:163826731ca689e9" with GapImagesOfIntegralPowerAssembly.vocabulary
