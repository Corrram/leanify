import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinate equivalences for supports and function arguments.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoordinateEquivalences/article.tex --lean tests/GapCoordinateEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoordinateEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoordinateEquivalences "article.tex" "fnv1a64:ddf9cbccf86e1690" with GapCoordinateEquivalences.vocabulary
