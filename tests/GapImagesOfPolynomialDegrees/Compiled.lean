import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfPolynomialDegrees.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfPolynomialDegrees/article.tex --lean tests/GapImagesOfPolynomialDegrees/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfPolynomialDegrees.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfPolynomialDegrees "article.tex" "fnv1a64:0156df7950b51cb5" with GapImagesOfPolynomialDegrees.vocabulary
