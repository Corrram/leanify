import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Permutations of fibers.
Regenerate the pin with

    lake exe leanify prepare tests/GapAssemblingFiberPermutations/article.tex --lean tests/GapAssemblingFiberPermutations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAssemblingFiberPermutations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAssemblingFiberPermutations "article.tex" "fnv1a64:c406d5a9f8dc74a1" with GapAssemblingFiberPermutations.vocabulary
