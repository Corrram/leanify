import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Duality of pullbacks and pushouts.
Regenerate the pin with

    lake exe leanify prepare tests/GapDualDiagramSquares/article.tex --lean tests/GapDualDiagramSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDualDiagramSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDualDiagramSquares "article.tex" "fnv1a64:76b3d0a84a18690b" with GapDualDiagramSquares.vocabulary
