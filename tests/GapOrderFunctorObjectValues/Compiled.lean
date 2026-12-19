import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The functor corresponding to a monotone map.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderFunctorObjectValues/article.tex --lean tests/GapOrderFunctorObjectValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderFunctorObjectValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderFunctorObjectValues "article.tex" "fnv1a64:133e219717873c92" with GapOrderFunctorObjectValues.vocabulary
