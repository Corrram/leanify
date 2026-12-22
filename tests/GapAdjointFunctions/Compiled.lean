import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Isometries, quotients and recurrence coefficients.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjointFunctions/article.tex --lean tests/GapAdjointFunctions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjointFunctions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjointFunctions "article.tex" "fnv1a64:9899c00846fb6c02" with GapAdjointFunctions.vocabulary
