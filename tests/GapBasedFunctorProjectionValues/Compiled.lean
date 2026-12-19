import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projection of a category over a base defined by a functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapBasedFunctorProjectionValues/article.tex --lean tests/GapBasedFunctorProjectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBasedFunctorProjectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBasedFunctorProjectionValues "article.tex" "fnv1a64:6611131f0cd060e9" with GapBasedFunctorProjectionValues.vocabulary
