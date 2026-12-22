import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfNormalFiniteIndex.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfNormalFiniteIndex/article.tex --lean tests/GapImagesOfNormalFiniteIndex/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfNormalFiniteIndex.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfNormalFiniteIndex "article.tex" "fnv1a64:279fb6a5a17f2c13" with GapImagesOfNormalFiniteIndex.vocabulary
