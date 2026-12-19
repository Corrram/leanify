import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ordinary vertices of a wide pullback shape.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjoinedTerminalShapeValues/article.tex --lean tests/GapAdjoinedTerminalShapeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjoinedTerminalShapeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjoinedTerminalShapeValues "article.tex" "fnv1a64:9c401a90cdef2a45" with GapAdjoinedTerminalShapeValues.vocabulary
