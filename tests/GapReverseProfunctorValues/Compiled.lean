import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The reverse profunctor acts by precomposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapReverseProfunctorValues/article.tex --lean tests/GapReverseProfunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReverseProfunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReverseProfunctorValues "article.tex" "fnv1a64:11a856c604bb65a8" with GapReverseProfunctorValues.vocabulary
