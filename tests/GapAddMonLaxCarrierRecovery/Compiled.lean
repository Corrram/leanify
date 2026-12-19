import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an internal additive monoid from a lax monoidal functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddMonLaxCarrierRecovery/article.tex --lean tests/GapAddMonLaxCarrierRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddMonLaxCarrierRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddMonLaxCarrierRecovery "article.tex" "fnv1a64:acbc61e87c39a9f2" with GapAddMonLaxCarrierRecovery.vocabulary
