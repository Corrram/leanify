import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfActionWithAbsorption.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfActionWithAbsorption/article.tex --lean tests/GapImagesOfActionWithAbsorption/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfActionWithAbsorption.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfActionWithAbsorption "article.tex" "fnv1a64:31013b525559c13a" with GapImagesOfActionWithAbsorption.vocabulary
