import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Induced orders.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderPullbackPresentations/article.tex --lean tests/GapOrderPullbackPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderPullbackPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderPullbackPresentations "article.tex" "fnv1a64:6fbd6a0b7a2d8e79" with GapOrderPullbackPresentations.vocabulary
