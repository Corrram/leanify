import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The permutation subgroup of a faithful action.
Regenerate the pin with

    lake exe leanify prepare tests/GapActionPermutations/article.tex --lean tests/GapActionPermutations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActionPermutations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActionPermutations "article.tex" "fnv1a64:8c116ed68a0373ee" with GapActionPermutations.vocabulary
