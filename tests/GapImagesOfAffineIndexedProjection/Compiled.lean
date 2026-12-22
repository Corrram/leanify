import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAffineIndexedProjection.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAffineIndexedProjection/article.tex --lean tests/GapImagesOfAffineIndexedProjection/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAffineIndexedProjection.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAffineIndexedProjection "article.tex" "fnv1a64:fe6c1f64ede8a5f0" with GapImagesOfAffineIndexedProjection.vocabulary
