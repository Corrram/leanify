import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation after shrinking a transformation of small functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmallFunctorTransformationValues/article.tex --lean tests/GapSmallFunctorTransformationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmallFunctorTransformationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmallFunctorTransformationValues "article.tex" "fnv1a64:cc7e7669bf896bc4" with GapSmallFunctorTransformationValues.vocabulary
