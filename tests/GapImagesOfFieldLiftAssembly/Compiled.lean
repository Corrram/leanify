import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfFieldLiftAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfFieldLiftAssembly/article.tex --lean tests/GapImagesOfFieldLiftAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfFieldLiftAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfFieldLiftAssembly "article.tex" "fnv1a64:cc2471ddbe33eca8" with GapImagesOfFieldLiftAssembly.vocabulary
