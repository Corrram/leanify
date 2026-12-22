import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mapping a degree zero hypercover along a functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapZeroHypercoverFunctorValues/article.tex --lean tests/GapZeroHypercoverFunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapZeroHypercoverFunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapZeroHypercoverFunctorValues "article.tex" "fnv1a64:dbf2124ef892641c" with GapZeroHypercoverFunctorValues.vocabulary
