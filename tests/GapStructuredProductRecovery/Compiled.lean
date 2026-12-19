import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering structured arrows from their product.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredProductRecovery/article.tex --lean tests/GapStructuredProductRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredProductRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredProductRecovery "article.tex" "fnv1a64:1ba9ca7391965e60" with GapStructuredProductRecovery.vocabulary
