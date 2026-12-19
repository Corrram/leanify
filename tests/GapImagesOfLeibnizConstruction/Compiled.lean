import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfLeibnizConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfLeibnizConstruction/article.tex --lean tests/GapImagesOfLeibnizConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfLeibnizConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfLeibnizConstruction "article.tex" "fnv1a64:10262ba7f5691826" with GapImagesOfLeibnizConstruction.vocabulary
