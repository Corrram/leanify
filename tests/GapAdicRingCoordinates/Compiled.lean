import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reduction and recovery in adic completions.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdicRingCoordinates/article.tex --lean tests/GapAdicRingCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdicRingCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdicRingCoordinates "article.tex" "fnv1a64:9fdaaef998ae51a6" with GapAdicRingCoordinates.vocabulary
