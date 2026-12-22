import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfPolynomialPermutation.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfPolynomialPermutation/article.tex --lean tests/GapImagesOfPolynomialPermutation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfPolynomialPermutation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfPolynomialPermutation "article.tex" "fnv1a64:a3fab070cc005432" with GapImagesOfPolynomialPermutation.vocabulary
