import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the costructured inverse projection.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredPreProjectionComparisonValues/article.tex --lean tests/GapCostructuredPreProjectionComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredPreProjectionComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredPreProjectionComparisonValues "article.tex" "fnv1a64:f175e5952895c99f" with GapCostructuredPreProjectionComparisonValues.vocabulary
