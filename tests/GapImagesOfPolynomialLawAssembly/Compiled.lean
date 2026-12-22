import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfPolynomialLawAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfPolynomialLawAssembly/article.tex --lean tests/GapImagesOfPolynomialLawAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfPolynomialLawAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfPolynomialLawAssembly "article.tex" "fnv1a64:0ad83426f5e0665c" with GapImagesOfPolynomialLawAssembly.vocabulary
