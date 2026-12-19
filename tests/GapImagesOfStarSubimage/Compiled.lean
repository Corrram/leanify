import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfStarSubimage.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfStarSubimage/article.tex --lean tests/GapImagesOfStarSubimage/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfStarSubimage.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfStarSubimage "article.tex" "fnv1a64:35b65384d744858a" with GapImagesOfStarSubimage.vocabulary
