import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Monotonicity of diagram vertices.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiagramVertices/article.tex --lean tests/GapDiagramVertices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiagramVertices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiagramVertices "article.tex" "fnv1a64:e007920f66c1a28e" with GapDiagramVertices.vocabulary
