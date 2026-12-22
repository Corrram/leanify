import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfShelfAssemblyMap.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfShelfAssemblyMap/article.tex --lean tests/GapImagesOfShelfAssemblyMap/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfShelfAssemblyMap.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfShelfAssemblyMap "article.tex" "fnv1a64:539dbc41fa478db8" with GapImagesOfShelfAssemblyMap.vocabulary
