import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfWittIsocrystalAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfWittIsocrystalAssembly/article.tex --lean tests/GapImagesOfWittIsocrystalAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfWittIsocrystalAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfWittIsocrystalAssembly "article.tex" "fnv1a64:ae6636ccda033836" with GapImagesOfWittIsocrystalAssembly.vocabulary
