import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Iterated wreath products.
Regenerate the pin with

    lake exe leanify prepare tests/GapIteratedWreathPermutations/article.tex --lean tests/GapIteratedWreathPermutations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIteratedWreathPermutations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIteratedWreathPermutations "article.tex" "fnv1a64:65e4edcdb3cd78d3" with GapIteratedWreathPermutations.vocabulary
