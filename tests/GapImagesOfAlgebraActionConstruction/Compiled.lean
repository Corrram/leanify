import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAlgebraActionConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAlgebraActionConstruction/article.tex --lean tests/GapImagesOfAlgebraActionConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAlgebraActionConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAlgebraActionConstruction "article.tex" "fnv1a64:1ea8ef1cda5f35bb" with GapImagesOfAlgebraActionConstruction.vocabulary
