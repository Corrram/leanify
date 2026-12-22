import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfStrongNormalizationAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfStrongNormalizationAssembly/article.tex --lean tests/GapImagesOfStrongNormalizationAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfStrongNormalizationAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfStrongNormalizationAssembly "article.tex" "fnv1a64:2a1d37ac48397456" with GapImagesOfStrongNormalizationAssembly.vocabulary
