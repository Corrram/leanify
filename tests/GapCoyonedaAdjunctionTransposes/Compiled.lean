import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The coyoneda comparison computes the transpose.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoyonedaAdjunctionTransposes/article.tex --lean tests/GapCoyonedaAdjunctionTransposes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoyonedaAdjunctionTransposes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoyonedaAdjunctionTransposes "article.tex" "fnv1a64:6497019e056a21b2" with GapCoyonedaAdjunctionTransposes.vocabulary
