import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Counting a walk from the terminal edge.
Regenerate the pin with

    lake exe leanify prepare tests/GapWalkRecursiveCounts/article.tex --lean tests/GapWalkRecursiveCounts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWalkRecursiveCounts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWalkRecursiveCounts "article.tex" "fnv1a64:dea6ce53497def98" with GapWalkRecursiveCounts.vocabulary
