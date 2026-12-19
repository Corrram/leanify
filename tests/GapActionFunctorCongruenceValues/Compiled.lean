import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting actions along a natural isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapActionFunctorCongruenceValues/article.tex --lean tests/GapActionFunctorCongruenceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActionFunctorCongruenceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActionFunctorCongruenceValues "article.tex" "fnv1a64:26c32d1d2edf2b8d" with GapActionFunctorCongruenceValues.vocabulary
