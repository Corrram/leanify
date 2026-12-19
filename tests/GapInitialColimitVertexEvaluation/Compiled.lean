import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring a cocone through evaluation at the initial object.
Regenerate the pin with

    lake exe leanify prepare tests/GapInitialColimitVertexEvaluation/article.tex --lean tests/GapInitialColimitVertexEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInitialColimitVertexEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInitialColimitVertexEvaluation "article.tex" "fnv1a64:16ab330744d4efe9" with GapInitialColimitVertexEvaluation.vocabulary
