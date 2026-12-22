import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal arrows for small diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiagramComparisons/article.tex --lean tests/GapDiagramComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiagramComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiagramComparisons "article.tex" "fnv1a64:88f709d8a4d848c0" with GapDiagramComparisons.vocabulary
