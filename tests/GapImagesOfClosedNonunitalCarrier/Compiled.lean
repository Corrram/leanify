import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfClosedNonunitalCarrier.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfClosedNonunitalCarrier/article.tex --lean tests/GapImagesOfClosedNonunitalCarrier/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfClosedNonunitalCarrier.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfClosedNonunitalCarrier "article.tex" "fnv1a64:eac7a49f87e4b6df" with GapImagesOfClosedNonunitalCarrier.vocabulary
