import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAlternatingFamilies.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAlternatingFamilies/article.tex --lean tests/GapImagesOfAlternatingFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAlternatingFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAlternatingFamilies "article.tex" "fnv1a64:5e3ab9f33b556621" with GapImagesOfAlternatingFamilies.vocabulary
