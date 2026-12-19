import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Morphism induction computes on both summands.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategorySumMorphismInductionValues/article.tex --lean tests/GapCategorySumMorphismInductionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategorySumMorphismInductionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategorySumMorphismInductionValues "article.tex" "fnv1a64:a480bd7633313eeb" with GapCategorySumMorphismInductionValues.vocabulary
