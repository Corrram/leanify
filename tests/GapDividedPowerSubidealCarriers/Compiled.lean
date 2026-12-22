import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying ideals of divided power subideals.
Regenerate the pin with

    lake exe leanify prepare tests/GapDividedPowerSubidealCarriers/article.tex --lean tests/GapDividedPowerSubidealCarriers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDividedPowerSubidealCarriers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDividedPowerSubidealCarriers "article.tex" "fnv1a64:92b07927cf9704f0" with GapDividedPowerSubidealCarriers.vocabulary
