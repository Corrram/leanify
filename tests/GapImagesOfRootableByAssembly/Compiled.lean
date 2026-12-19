import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfRootableByAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfRootableByAssembly/article.tex --lean tests/GapImagesOfRootableByAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfRootableByAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfRootableByAssembly "article.tex" "fnv1a64:7f049ecda2bfac36" with GapImagesOfRootableByAssembly.vocabulary
