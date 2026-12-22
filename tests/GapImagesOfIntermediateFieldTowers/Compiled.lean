import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfIntermediateFieldTowers.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfIntermediateFieldTowers/article.tex --lean tests/GapImagesOfIntermediateFieldTowers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfIntermediateFieldTowers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfIntermediateFieldTowers "article.tex" "fnv1a64:607959f6eafcb00b" with GapImagesOfIntermediateFieldTowers.vocabulary
