import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the uniqueness comparison for right derived functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightDerivedComparisonNaturality/article.tex --lean tests/GapRightDerivedComparisonNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightDerivedComparisonNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightDerivedComparisonNaturality "article.tex" "fnv1a64:8680ce9d9931ffd2" with GapRightDerivedComparisonNaturality.vocabulary
