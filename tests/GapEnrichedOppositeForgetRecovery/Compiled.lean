import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an arrow after forgetting enrichment and passing to the opposite category.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichedOppositeForgetRecovery/article.tex --lean tests/GapEnrichedOppositeForgetRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichedOppositeForgetRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichedOppositeForgetRecovery "article.tex" "fnv1a64:6bc5957d2f39547f" with GapEnrichedOppositeForgetRecovery.vocabulary
