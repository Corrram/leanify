import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right comparison functor and its left adjoint.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonadComparisonAdjointObjects/article.tex --lean tests/GapMonadComparisonAdjointObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonadComparisonAdjointObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonadComparisonAdjointObjects "article.tex" "fnv1a64:06257f20cdf17b62" with GapMonadComparisonAdjointObjects.vocabulary
