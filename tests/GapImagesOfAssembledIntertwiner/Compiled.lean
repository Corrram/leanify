import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAssembledIntertwiner.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAssembledIntertwiner/article.tex --lean tests/GapImagesOfAssembledIntertwiner/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAssembledIntertwiner.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAssembledIntertwiner "article.tex" "fnv1a64:9eb136b1d06e21c6" with GapImagesOfAssembledIntertwiner.vocabulary
