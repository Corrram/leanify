import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfRootPairingCategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfRootPairingCategory/article.tex --lean tests/GapImagesOfRootPairingCategory/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfRootPairingCategory.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfRootPairingCategory "article.tex" "fnv1a64:419beb5a9a5e52c0" with GapImagesOfRootPairingCategory.vocabulary
