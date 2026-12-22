import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The fiber comparison for the smallest topology.
Regenerate the pin with

    lake exe leanify prepare tests/GapBottomSiteFiberComparisonValues/article.tex --lean tests/GapBottomSiteFiberComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBottomSiteFiberComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBottomSiteFiberComparisonValues "article.tex" "fnv1a64:eb4e6ad70801fb83" with GapBottomSiteFiberComparisonValues.vocabulary
