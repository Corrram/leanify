import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Unions of substructures and partial isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapIncreasingSubstructureLimits/article.tex --lean tests/GapIncreasingSubstructureLimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIncreasingSubstructureLimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIncreasingSubstructureLimits "article.tex" "fnv1a64:e8bca947712419d2" with GapIncreasingSubstructureLimits.vocabulary
