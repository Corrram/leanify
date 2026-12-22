import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfInvariantRepresentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfInvariantRepresentation/article.tex --lean tests/GapImagesOfInvariantRepresentation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfInvariantRepresentation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfInvariantRepresentation "article.tex" "fnv1a64:6645869c0a96cca7" with GapImagesOfInvariantRepresentation.vocabulary
