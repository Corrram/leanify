import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The product functor on sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetProductFunctorMaps/article.tex --lean tests/GapSetProductFunctorMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetProductFunctorMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetProductFunctorMaps "article.tex" "fnv1a64:2f472c3ae8d8c701" with GapSetProductFunctorMaps.vocabulary
