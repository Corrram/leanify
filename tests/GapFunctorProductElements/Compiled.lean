import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection of a pair of elements of functor values.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorProductElements/article.tex --lean tests/GapFunctorProductElements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorProductElements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorProductElements "article.tex" "fnv1a64:2a8d73c829fa1af1" with GapFunctorProductElements.vocabulary
