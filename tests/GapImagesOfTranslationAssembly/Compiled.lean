import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfTranslationAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfTranslationAssembly/article.tex --lean tests/GapImagesOfTranslationAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfTranslationAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfTranslationAssembly "article.tex" "fnv1a64:ef3f897f2fee232c" with GapImagesOfTranslationAssembly.vocabulary
