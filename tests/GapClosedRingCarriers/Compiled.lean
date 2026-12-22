import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Subsets closed under ring operations.
Regenerate the pin with

    lake exe leanify prepare tests/GapClosedRingCarriers/article.tex --lean tests/GapClosedRingCarriers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClosedRingCarriers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClosedRingCarriers "article.tex" "fnv1a64:c059f4b60bd4e422" with GapClosedRingCarriers.vocabulary
