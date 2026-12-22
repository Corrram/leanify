import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAdditiveTorsorConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAdditiveTorsorConstruction/article.tex --lean tests/GapImagesOfAdditiveTorsorConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAdditiveTorsorConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAdditiveTorsorConstruction "article.tex" "fnv1a64:49cd372827f1ab49" with GapImagesOfAdditiveTorsorConstruction.vocabulary
