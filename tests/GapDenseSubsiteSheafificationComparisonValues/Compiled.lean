import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sheafification along an equivalence induced by a dense subsite.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseSubsiteSheafificationComparisonValues/article.tex --lean tests/GapDenseSubsiteSheafificationComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseSubsiteSheafificationComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseSubsiteSheafificationComparisonValues "article.tex" "fnv1a64:c6030f88b5d8af28" with GapDenseSubsiteSheafificationComparisonValues.vocabulary
