import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of indexed products.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndexedFunctorValues/article.tex --lean tests/GapIndexedFunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndexedFunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndexedFunctorValues "article.tex" "fnv1a64:985a028f68aaa9f5" with GapIndexedFunctorValues.vocabulary
