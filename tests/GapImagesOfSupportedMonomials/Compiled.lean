import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSupportedMonomials.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSupportedMonomials/article.tex --lean tests/GapImagesOfSupportedMonomials/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSupportedMonomials.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSupportedMonomials "article.tex" "fnv1a64:e268c6b5c0d148f9" with GapImagesOfSupportedMonomials.vocabulary
