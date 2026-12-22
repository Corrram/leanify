import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of absolute universality across an isomorphism of left lifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftLiftIsoAbsoluteComparisonValues/article.tex --lean tests/GapLeftLiftIsoAbsoluteComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftLiftIsoAbsoluteComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftLiftIsoAbsoluteComparisonValues "article.tex" "fnv1a64:1d8cd6d4c49b77e7" with GapLeftLiftIsoAbsoluteComparisonValues.vocabulary
