import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfEquidecompositionAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfEquidecompositionAssembly/article.tex --lean tests/GapImagesOfEquidecompositionAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfEquidecompositionAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfEquidecompositionAssembly "article.tex" "fnv1a64:d1dfd923b56dd1a3" with GapImagesOfEquidecompositionAssembly.vocabulary
