import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfQuotientFamilyAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfQuotientFamilyAssembly/article.tex --lean tests/GapImagesOfQuotientFamilyAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfQuotientFamilyAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfQuotientFamilyAssembly "article.tex" "fnv1a64:a15e3aadd0a0254d" with GapImagesOfQuotientFamilyAssembly.vocabulary
