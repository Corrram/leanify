import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfEquivariantSemiring.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfEquivariantSemiring/article.tex --lean tests/GapImagesOfEquivariantSemiring/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfEquivariantSemiring.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfEquivariantSemiring "article.tex" "fnv1a64:ac51775eacda75ff" with GapImagesOfEquivariantSemiring.vocabulary
