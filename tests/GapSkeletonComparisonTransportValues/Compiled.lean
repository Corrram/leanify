import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an arrow after transport to chosen skeletal representatives.
Regenerate the pin with

    lake exe leanify prepare tests/GapSkeletonComparisonTransportValues/article.tex --lean tests/GapSkeletonComparisonTransportValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSkeletonComparisonTransportValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSkeletonComparisonTransportValues "article.tex" "fnv1a64:28b08830307f0091" with GapSkeletonComparisonTransportValues.vocabulary
