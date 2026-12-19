import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSuccessorVariables.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSuccessorVariables/article.tex --lean tests/GapImagesOfSuccessorVariables/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSuccessorVariables.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSuccessorVariables "article.tex" "fnv1a64:f89d14f38b2f20a8" with GapImagesOfSuccessorVariables.vocabulary
