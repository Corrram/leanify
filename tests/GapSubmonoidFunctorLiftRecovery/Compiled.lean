import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a transformation through a submonoid functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubmonoidFunctorLiftRecovery/article.tex --lean tests/GapSubmonoidFunctorLiftRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubmonoidFunctorLiftRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubmonoidFunctorLiftRecovery "article.tex" "fnv1a64:c29fb303a7d65e90" with GapSubmonoidFunctorLiftRecovery.vocabulary
