import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The representing point of a slice at a strict initial object.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictInitialFullSliceChoice/article.tex --lean tests/GapStrictInitialFullSliceChoice/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictInitialFullSliceChoice.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictInitialFullSliceChoice "article.tex" "fnv1a64:6d72af0da07ebce4" with GapStrictInitialFullSliceChoice.vocabulary
