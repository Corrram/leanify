import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAdditiveScales.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAdditiveScales/article.tex --lean tests/GapImagesOfAdditiveScales/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAdditiveScales.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAdditiveScales "article.tex" "fnv1a64:1ad17d3ef8563e2a" with GapImagesOfAdditiveScales.vocabulary
