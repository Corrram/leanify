import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Values of the cycle and short complex functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapComplexFunctorValues/article.tex --lean tests/GapComplexFunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComplexFunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComplexFunctorValues "article.tex" "fnv1a64:bf01c941b7b43467" with GapComplexFunctorValues.vocabulary
