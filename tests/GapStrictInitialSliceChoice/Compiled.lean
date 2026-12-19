import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The representing point of a restricted slice.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictInitialSliceChoice/article.tex --lean tests/GapStrictInitialSliceChoice/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictInitialSliceChoice.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictInitialSliceChoice "article.tex" "fnv1a64:5c571a3e39ff43bd" with GapStrictInitialSliceChoice.vocabulary
