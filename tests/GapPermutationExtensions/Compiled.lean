import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Permutations on subsets and their complements.
Regenerate the pin with

    lake exe leanify prepare tests/GapPermutationExtensions/article.tex --lean tests/GapPermutationExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPermutationExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPermutationExtensions "article.tex" "fnv1a64:5f8f0a03492ae75d" with GapPermutationExtensions.vocabulary
