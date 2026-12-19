import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfEtaleConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfEtaleConstruction/article.tex --lean tests/GapImagesOfEtaleConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfEtaleConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfEtaleConstruction "article.tex" "fnv1a64:6c6a52bbd6bd92c8" with GapImagesOfEtaleConstruction.vocabulary
