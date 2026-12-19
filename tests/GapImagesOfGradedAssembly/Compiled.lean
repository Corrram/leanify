import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfGradedAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfGradedAssembly/article.tex --lean tests/GapImagesOfGradedAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfGradedAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfGradedAssembly "article.tex" "fnv1a64:d0282bf095f1713e" with GapImagesOfGradedAssembly.vocabulary
