import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinates in a chosen free group basis.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeGroupWordCoordinates/article.tex --lean tests/GapFreeGroupWordCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeGroupWordCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeGroupWordCoordinates "article.tex" "fnv1a64:965c032d720b41f4" with GapFreeGroupWordCoordinates.vocabulary
