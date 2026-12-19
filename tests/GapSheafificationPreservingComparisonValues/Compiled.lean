import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The forward comparison for composition preserving sheafification.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafificationPreservingComparisonValues/article.tex --lean tests/GapSheafificationPreservingComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafificationPreservingComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafificationPreservingComparisonValues "article.tex" "fnv1a64:c8565ca2c575cc74" with GapSheafificationPreservingComparisonValues.vocabulary
