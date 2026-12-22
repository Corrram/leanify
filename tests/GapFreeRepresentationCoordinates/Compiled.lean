import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Free representations and their coordinates.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeRepresentationCoordinates/article.tex --lean tests/GapFreeRepresentationCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeRepresentationCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeRepresentationCoordinates "article.tex" "fnv1a64:f95c221fada51d77" with GapFreeRepresentationCoordinates.vocabulary
