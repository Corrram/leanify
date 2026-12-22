import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAffineRestriction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAffineRestriction/article.tex --lean tests/GapImagesOfAffineRestriction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAffineRestriction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAffineRestriction "article.tex" "fnv1a64:d1d296454f2602fb" with GapImagesOfAffineRestriction.vocabulary
