import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an internal monoid from a lax monoidal functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonLaxCarrierRecovery/article.tex --lean tests/GapMonLaxCarrierRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonLaxCarrierRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonLaxCarrierRecovery "article.tex" "fnv1a64:11b51c31300f65ea" with GapMonLaxCarrierRecovery.vocabulary
