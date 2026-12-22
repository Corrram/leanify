import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The lifted coyoneda comparison computes the lifted transpose.
Regenerate the pin with

    lake exe leanify prepare tests/GapLiftedCoyonedaAdjunctionTransposes/article.tex --lean tests/GapLiftedCoyonedaAdjunctionTransposes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLiftedCoyonedaAdjunctionTransposes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLiftedCoyonedaAdjunctionTransposes "article.tex" "fnv1a64:19dba989d42a1aa4" with GapLiftedCoyonedaAdjunctionTransposes.vocabulary
