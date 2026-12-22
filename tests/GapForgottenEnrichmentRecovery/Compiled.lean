import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an object after forgetting enrichment.
Regenerate the pin with

    lake exe leanify prepare tests/GapForgottenEnrichmentRecovery/article.tex --lean tests/GapForgottenEnrichmentRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapForgottenEnrichmentRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapForgottenEnrichmentRecovery "article.tex" "fnv1a64:67b9e83cbb2b9950" with GapForgottenEnrichmentRecovery.vocabulary
