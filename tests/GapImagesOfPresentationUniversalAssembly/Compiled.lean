import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfPresentationUniversalAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfPresentationUniversalAssembly/article.tex --lean tests/GapImagesOfPresentationUniversalAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfPresentationUniversalAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfPresentationUniversalAssembly "article.tex" "fnv1a64:0721d874f92aa531" with GapImagesOfPresentationUniversalAssembly.vocabulary
