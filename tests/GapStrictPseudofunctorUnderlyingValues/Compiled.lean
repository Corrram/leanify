import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying functor of a strict pseudofunctor.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictPseudofunctorUnderlyingValues/article.tex --lean tests/GapStrictPseudofunctorUnderlyingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictPseudofunctorUnderlyingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictPseudofunctorUnderlyingValues "article.tex" "fnv1a64:071a71b8ba94bdbb" with GapStrictPseudofunctorUnderlyingValues.vocabulary
