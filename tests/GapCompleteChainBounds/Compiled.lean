import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Chains and completeness.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompleteChainBounds/article.tex --lean tests/GapCompleteChainBounds/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompleteChainBounds.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompleteChainBounds "article.tex" "fnv1a64:c32c6b3f25d8e1c4" with GapCompleteChainBounds.vocabulary
