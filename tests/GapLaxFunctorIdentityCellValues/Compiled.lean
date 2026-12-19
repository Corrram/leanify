import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity comparison for a lax functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxFunctorIdentityCellValues/article.tex --lean tests/GapLaxFunctorIdentityCellValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxFunctorIdentityCellValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxFunctorIdentityCellValues "article.tex" "fnv1a64:58079fb38125614d" with GapLaxFunctorIdentityCellValues.vocabulary
