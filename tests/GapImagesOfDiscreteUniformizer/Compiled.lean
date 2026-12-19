import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfDiscreteUniformizer.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfDiscreteUniformizer/article.tex --lean tests/GapImagesOfDiscreteUniformizer/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfDiscreteUniformizer.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfDiscreteUniformizer "article.tex" "fnv1a64:b1ca0bc6c6060290" with GapImagesOfDiscreteUniformizer.vocabulary
