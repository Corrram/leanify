import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfDoubleNegationConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfDoubleNegationConstruction/article.tex --lean tests/GapImagesOfDoubleNegationConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfDoubleNegationConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfDoubleNegationConstruction "article.tex" "fnv1a64:b4d6681dff2155c8" with GapImagesOfDoubleNegationConstruction.vocabulary
