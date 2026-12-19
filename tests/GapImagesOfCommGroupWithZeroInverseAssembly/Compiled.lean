import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCommGroupWithZeroInverseAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCommGroupWithZeroInverseAssembly/article.tex --lean tests/GapImagesOfCommGroupWithZeroInverseAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCommGroupWithZeroInverseAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCommGroupWithZeroInverseAssembly "article.tex" "fnv1a64:709d45e0b93fea57" with GapImagesOfCommGroupWithZeroInverseAssembly.vocabulary
