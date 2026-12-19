import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Parallel scheme maps over the base agree after restriction along the limit cone.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineComparisonCone/article.tex --lean tests/GapAffineComparisonCone/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineComparisonCone.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineComparisonCone "article.tex" "fnv1a64:982cf28b70ba5696" with GapAffineComparisonCone.vocabulary
