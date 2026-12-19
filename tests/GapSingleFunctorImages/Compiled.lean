import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Postcomposition of families compatible with shifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingleFunctorImages/article.tex --lean tests/GapSingleFunctorImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingleFunctorImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingleFunctorImages "article.tex" "fnv1a64:f8a078c78f7e0d98" with GapSingleFunctorImages.vocabulary
