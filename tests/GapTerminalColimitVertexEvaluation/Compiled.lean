import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring a cocone through evaluation at the terminal object.
Regenerate the pin with

    lake exe leanify prepare tests/GapTerminalColimitVertexEvaluation/article.tex --lean tests/GapTerminalColimitVertexEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTerminalColimitVertexEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTerminalColimitVertexEvaluation "article.tex" "fnv1a64:31b676fe301fc8c5" with GapTerminalColimitVertexEvaluation.vocabulary
