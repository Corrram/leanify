import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Split pairs under a functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapSplitFunctorPairs/article.tex --lean tests/GapSplitFunctorPairs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSplitFunctorPairs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSplitFunctorPairs "article.tex" "fnv1a64:41a73e96ad2b95a8" with GapSplitFunctorPairs.vocabulary
