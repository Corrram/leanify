import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfLocalizationAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfLocalizationAssembly/article.tex --lean tests/GapImagesOfLocalizationAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfLocalizationAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfLocalizationAssembly "article.tex" "fnv1a64:fac0826d2b77cc2b" with GapImagesOfLocalizationAssembly.vocabulary
