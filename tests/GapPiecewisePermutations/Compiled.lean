import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Permutations on complementary subsets.
Regenerate the pin with

    lake exe leanify prepare tests/GapPiecewisePermutations/article.tex --lean tests/GapPiecewisePermutations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPiecewisePermutations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPiecewisePermutations "article.tex" "fnv1a64:38b8c920cb897462" with GapPiecewisePermutations.vocabulary
