import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Interchanging functors on a sum of categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapSummedFunctorInterchange/article.tex --lean tests/GapSummedFunctorInterchange/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSummedFunctorInterchange.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSummedFunctorInterchange "article.tex" "fnv1a64:50c5dc566df2ebe1" with GapSummedFunctorInterchange.vocabulary
