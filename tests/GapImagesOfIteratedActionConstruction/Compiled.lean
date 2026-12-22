import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfIteratedActionConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfIteratedActionConstruction/article.tex --lean tests/GapImagesOfIteratedActionConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfIteratedActionConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfIteratedActionConstruction "article.tex" "fnv1a64:946291c320cbb1c0" with GapImagesOfIteratedActionConstruction.vocabulary
