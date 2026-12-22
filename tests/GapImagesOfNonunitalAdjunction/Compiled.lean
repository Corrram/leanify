import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfNonunitalAdjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfNonunitalAdjunction/article.tex --lean tests/GapImagesOfNonunitalAdjunction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfNonunitalAdjunction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfNonunitalAdjunction "article.tex" "fnv1a64:930eea07c8379d91" with GapImagesOfNonunitalAdjunction.vocabulary
