import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfFiniteAlgebraPresentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfFiniteAlgebraPresentation/article.tex --lean tests/GapImagesOfFiniteAlgebraPresentation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfFiniteAlgebraPresentation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfFiniteAlgebraPresentation "article.tex" "fnv1a64:953bc522188bad0d" with GapImagesOfFiniteAlgebraPresentation.vocabulary
