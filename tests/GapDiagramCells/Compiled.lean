import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows and columns of Young diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiagramCells/article.tex --lean tests/GapDiagramCells/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiagramCells.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiagramCells "article.tex" "fnv1a64:27501325adc3f40d" with GapDiagramCells.vocabulary
