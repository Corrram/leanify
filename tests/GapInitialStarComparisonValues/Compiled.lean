import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The new initial object and the chosen initial object.
Regenerate the pin with

    lake exe leanify prepare tests/GapInitialStarComparisonValues/article.tex --lean tests/GapInitialStarComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInitialStarComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInitialStarComparisonValues "article.tex" "fnv1a64:75ab79a2cd0c994f" with GapInitialStarComparisonValues.vocabulary
