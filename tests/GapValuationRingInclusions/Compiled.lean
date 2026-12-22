import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inclusions of valuation rings and their value groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapValuationRingInclusions/article.tex --lean tests/GapValuationRingInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapValuationRingInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapValuationRingInclusions "article.tex" "fnv1a64:5daea967615e2420" with GapValuationRingInclusions.vocabulary
