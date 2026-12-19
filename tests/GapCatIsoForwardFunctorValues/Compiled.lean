import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The forward functor of the equivalence induced by an isomorphism of categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatIsoForwardFunctorValues/article.tex --lean tests/GapCatIsoForwardFunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatIsoForwardFunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatIsoForwardFunctorValues "article.tex" "fnv1a64:ff7ff946cbea8ae9" with GapCatIsoForwardFunctorValues.vocabulary
