import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of the lifted sieve and Yoneda comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapLiftedSieveComparisonValues/article.tex --lean tests/GapLiftedSieveComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLiftedSieveComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLiftedSieveComparisonValues "article.tex" "fnv1a64:8ac896d861c5bdc5" with GapLiftedSieveComparisonValues.vocabulary
