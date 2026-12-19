import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfRingInvolutionAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfRingInvolutionAssembly/article.tex --lean tests/GapImagesOfRingInvolutionAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfRingInvolutionAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfRingInvolutionAssembly "article.tex" "fnv1a64:63f3b6849ce4c196" with GapImagesOfRingInvolutionAssembly.vocabulary
