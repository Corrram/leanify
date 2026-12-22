import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSemiringExtensionMaps.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSemiringExtensionMaps/article.tex --lean tests/GapImagesOfSemiringExtensionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSemiringExtensionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSemiringExtensionMaps "article.tex" "fnv1a64:65b7cd6b7655fe1b" with GapImagesOfSemiringExtensionMaps.vocabulary
