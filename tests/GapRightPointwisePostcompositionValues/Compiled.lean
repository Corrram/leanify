import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Postcomposition of a pointwise right Kan extension at a given object.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightPointwisePostcompositionValues/article.tex --lean tests/GapRightPointwisePostcompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightPointwisePostcompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightPointwisePostcompositionValues "article.tex" "fnv1a64:8c2c2e55a62c8ff1" with GapRightPointwisePostcompositionValues.vocabulary
