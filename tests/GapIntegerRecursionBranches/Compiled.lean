import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Counting steps from a base integer.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntegerRecursionBranches/article.tex --lean tests/GapIntegerRecursionBranches/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntegerRecursionBranches.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntegerRecursionBranches "article.tex" "fnv1a64:6537f6b72e5c01f3" with GapIntegerRecursionBranches.vocabulary
