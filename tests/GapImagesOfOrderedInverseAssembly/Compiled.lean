import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfOrderedInverseAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfOrderedInverseAssembly/article.tex --lean tests/GapImagesOfOrderedInverseAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfOrderedInverseAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfOrderedInverseAssembly "article.tex" "fnv1a64:d53e576083a10610" with GapImagesOfOrderedInverseAssembly.vocabulary
