import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Postcomposition of a pointwise left Kan extension at a given object.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftPointwisePostcompositionValues/article.tex --lean tests/GapLeftPointwisePostcompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftPointwisePostcompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftPointwisePostcompositionValues "article.tex" "fnv1a64:c5cc8541fa1dc150" with GapLeftPointwisePostcompositionValues.vocabulary
