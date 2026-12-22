import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects before and after forgetting enrichment.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnderlyingObjectRecovery/article.tex --lean tests/GapUnderlyingObjectRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnderlyingObjectRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnderlyingObjectRecovery "article.tex" "fnv1a64:e40e4de05ffc3977" with GapUnderlyingObjectRecovery.vocabulary
