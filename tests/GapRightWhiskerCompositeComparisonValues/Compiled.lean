import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right whiskering comparison at a composite.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightWhiskerCompositeComparisonValues/article.tex --lean tests/GapRightWhiskerCompositeComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightWhiskerCompositeComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightWhiskerCompositeComparisonValues "article.tex" "fnv1a64:1e91b98d43155834" with GapRightWhiskerCompositeComparisonValues.vocabulary
