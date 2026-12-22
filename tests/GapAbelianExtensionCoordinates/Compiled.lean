import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Abelian extensions in coordinates.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianExtensionCoordinates/article.tex --lean tests/GapAbelianExtensionCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianExtensionCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianExtensionCoordinates "article.tex" "fnv1a64:aded421ccd30c963" with GapAbelianExtensionCoordinates.vocabulary
