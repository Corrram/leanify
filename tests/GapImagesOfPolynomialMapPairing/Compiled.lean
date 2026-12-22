import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfPolynomialMapPairing.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfPolynomialMapPairing/article.tex --lean tests/GapImagesOfPolynomialMapPairing/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfPolynomialMapPairing.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfPolynomialMapPairing "article.tex" "fnv1a64:82c689ec2ed5b97e" with GapImagesOfPolynomialMapPairing.vocabulary
