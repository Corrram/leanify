import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a functor by restricting its free groupoid lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeGroupoidFunctorRecovery/article.tex --lean tests/GapFreeGroupoidFunctorRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeGroupoidFunctorRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeGroupoidFunctorRecovery "article.tex" "fnv1a64:4f0fcf393cb0e7e9" with GapFreeGroupoidFunctorRecovery.vocabulary
