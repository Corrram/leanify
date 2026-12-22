import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfNormalizationShear.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfNormalizationShear/article.tex --lean tests/GapImagesOfNormalizationShear/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfNormalizationShear.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfNormalizationShear "article.tex" "fnv1a64:45195e857859926b" with GapImagesOfNormalizationShear.vocabulary
