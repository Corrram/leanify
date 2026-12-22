import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfNormalizedGcdAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfNormalizedGcdAssembly/article.tex --lean tests/GapImagesOfNormalizedGcdAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfNormalizedGcdAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfNormalizedGcdAssembly "article.tex" "fnv1a64:0e5a65480d5eea06" with GapImagesOfNormalizedGcdAssembly.vocabulary
