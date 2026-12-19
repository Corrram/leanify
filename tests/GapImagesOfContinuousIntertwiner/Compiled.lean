import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfContinuousIntertwiner.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfContinuousIntertwiner/article.tex --lean tests/GapImagesOfContinuousIntertwiner/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfContinuousIntertwiner.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfContinuousIntertwiner "article.tex" "fnv1a64:8fe0fa8a9df60a87" with GapImagesOfContinuousIntertwiner.vocabulary
