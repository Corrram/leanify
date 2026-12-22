import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfTranslationRelationAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfTranslationRelationAssembly/article.tex --lean tests/GapImagesOfTranslationRelationAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfTranslationRelationAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfTranslationRelationAssembly "article.tex" "fnv1a64:98d8b14be0400d41" with GapImagesOfTranslationRelationAssembly.vocabulary
