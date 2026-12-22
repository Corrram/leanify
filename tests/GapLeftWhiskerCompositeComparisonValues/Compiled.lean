import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left whiskering comparison at a composite.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftWhiskerCompositeComparisonValues/article.tex --lean tests/GapLeftWhiskerCompositeComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftWhiskerCompositeComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftWhiskerCompositeComparisonValues "article.tex" "fnv1a64:3d6b8fc30026eec5" with GapLeftWhiskerCompositeComparisonValues.vocabulary
