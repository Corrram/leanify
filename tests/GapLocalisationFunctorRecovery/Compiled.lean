import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting and restricting an inverting functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalisationFunctorRecovery/article.tex --lean tests/GapLocalisationFunctorRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalisationFunctorRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalisationFunctorRecovery "article.tex" "fnv1a64:6f07c8196a6e587e" with GapLocalisationFunctorRecovery.vocabulary
