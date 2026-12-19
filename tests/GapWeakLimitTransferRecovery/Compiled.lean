import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Weak limit lifts after transport by an isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeakLimitTransferRecovery/article.tex --lean tests/GapWeakLimitTransferRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeakLimitTransferRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeakLimitTransferRecovery "article.tex" "fnv1a64:d8c491df2037c655" with GapWeakLimitTransferRecovery.vocabulary
