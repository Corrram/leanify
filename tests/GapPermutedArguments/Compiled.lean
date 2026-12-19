import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reordering functor arguments.
Regenerate the pin with

    lake exe leanify prepare tests/GapPermutedArguments/article.tex --lean tests/GapPermutedArguments/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPermutedArguments.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPermutedArguments "article.tex" "fnv1a64:66ce7cbeaae69fc8" with GapPermutedArguments.vocabulary
