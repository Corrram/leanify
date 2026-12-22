import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfWittCoefficientAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfWittCoefficientAssembly/article.tex --lean tests/GapImagesOfWittCoefficientAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfWittCoefficientAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfWittCoefficientAssembly "article.tex" "fnv1a64:9a8e93cb4a079b09" with GapImagesOfWittCoefficientAssembly.vocabulary
