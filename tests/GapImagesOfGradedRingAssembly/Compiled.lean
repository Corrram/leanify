import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfGradedRingAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfGradedRingAssembly/article.tex --lean tests/GapImagesOfGradedRingAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfGradedRingAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfGradedRingAssembly "article.tex" "fnv1a64:e3fcc420c2984421" with GapImagesOfGradedRingAssembly.vocabulary
