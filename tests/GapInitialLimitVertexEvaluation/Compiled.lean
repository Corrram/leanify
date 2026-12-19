import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring a cone through evaluation at the initial object.
Regenerate the pin with

    lake exe leanify prepare tests/GapInitialLimitVertexEvaluation/article.tex --lean tests/GapInitialLimitVertexEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInitialLimitVertexEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInitialLimitVertexEvaluation "article.tex" "fnv1a64:ec3096ad5bfe6149" with GapInitialLimitVertexEvaluation.vocabulary
