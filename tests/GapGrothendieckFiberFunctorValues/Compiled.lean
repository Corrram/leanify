import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Values of the functor assembled from the fibers.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckFiberFunctorValues/article.tex --lean tests/GapGrothendieckFiberFunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckFiberFunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckFiberFunctorValues "article.tex" "fnv1a64:d0cc44e8d6fe73e4" with GapGrothendieckFiberFunctorValues.vocabulary
