import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfHahnSeedAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfHahnSeedAssembly/article.tex --lean tests/GapImagesOfHahnSeedAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfHahnSeedAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfHahnSeedAssembly "article.tex" "fnv1a64:eca43a2b3e53cd1e" with GapImagesOfHahnSeedAssembly.vocabulary
