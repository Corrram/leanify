import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of universality for a whiskered right lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightLiftWhiskerKanTransportValues/article.tex --lean tests/GapRightLiftWhiskerKanTransportValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightLiftWhiskerKanTransportValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightLiftWhiskerKanTransportValues "article.tex" "fnv1a64:004c6444d474e9ab" with GapRightLiftWhiskerKanTransportValues.vocabulary
