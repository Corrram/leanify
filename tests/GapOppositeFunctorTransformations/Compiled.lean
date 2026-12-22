import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Taking opposites of natural transformations.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeFunctorTransformations/article.tex --lean tests/GapOppositeFunctorTransformations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeFunctorTransformations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeFunctorTransformations "article.tex" "fnv1a64:56191c9e7e1fd488" with GapOppositeFunctorTransformations.vocabulary
