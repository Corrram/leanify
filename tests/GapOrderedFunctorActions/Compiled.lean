import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality for ordered structures.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderedFunctorActions/article.tex --lean tests/GapOrderedFunctorActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderedFunctorActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderedFunctorActions "article.tex" "fnv1a64:24078a9a0d3b37c8" with GapOrderedFunctorActions.vocabulary
