import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfFiniteHom.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfFiniteHom/article.tex --lean tests/GapImagesOfFiniteHom/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfFiniteHom.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfFiniteHom "article.tex" "fnv1a64:6a61fd2e2ed3d725" with GapImagesOfFiniteHom.vocabulary
