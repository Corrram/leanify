import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two refinements between a covering family and its deduplication.
Regenerate the pin with

    lake exe leanify prepare tests/GapShrunkFamilyRefinementValues/article.tex --lean tests/GapShrunkFamilyRefinementValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShrunkFamilyRefinementValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShrunkFamilyRefinementValues "article.tex" "fnv1a64:b8952d1ae0933e65" with GapShrunkFamilyRefinementValues.vocabulary
