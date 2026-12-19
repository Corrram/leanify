import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfFractionalPairAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfFractionalPairAssembly/article.tex --lean tests/GapImagesOfFractionalPairAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfFractionalPairAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfFractionalPairAssembly "article.tex" "fnv1a64:f65449c92ed5f917" with GapImagesOfFractionalPairAssembly.vocabulary
