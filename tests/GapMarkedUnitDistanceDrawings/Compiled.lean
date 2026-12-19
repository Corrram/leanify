import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Unit distance drawings.
Regenerate the pin with

    lake exe leanify prepare tests/GapMarkedUnitDistanceDrawings/article.tex --lean tests/GapMarkedUnitDistanceDrawings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMarkedUnitDistanceDrawings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMarkedUnitDistanceDrawings "article.tex" "fnv1a64:cce115ff70157938" with GapMarkedUnitDistanceDrawings.vocabulary
