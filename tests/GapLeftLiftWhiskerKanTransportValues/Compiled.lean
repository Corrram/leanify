import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of universality for a whiskered left lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftLiftWhiskerKanTransportValues/article.tex --lean tests/GapLeftLiftWhiskerKanTransportValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftLiftWhiskerKanTransportValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftLiftWhiskerKanTransportValues "article.tex" "fnv1a64:fac35df23db0b688" with GapLeftLiftWhiskerKanTransportValues.vocabulary
