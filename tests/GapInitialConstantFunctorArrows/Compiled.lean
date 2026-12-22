import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Initial constant functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapInitialConstantFunctorArrows/article.tex --lean tests/GapInitialConstantFunctorArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInitialConstantFunctorArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInitialConstantFunctorArrows "article.tex" "fnv1a64:5a0ecfa00ed74f23" with GapInitialConstantFunctorArrows.vocabulary
