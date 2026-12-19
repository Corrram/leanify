import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Periodic homology and cohomology of finite cyclic groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapCyclicComparisons/article.tex --lean tests/GapCyclicComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCyclicComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCyclicComparisons "article.tex" "fnv1a64:35f707d7137a4f78" with GapCyclicComparisons.vocabulary
