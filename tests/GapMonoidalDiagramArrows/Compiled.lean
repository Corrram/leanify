import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying maps of a diagram of monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidalDiagramArrows/article.tex --lean tests/GapMonoidalDiagramArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidalDiagramArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidalDiagramArrows "article.tex" "fnv1a64:6803eb4b7e50b6da" with GapMonoidalDiagramArrows.vocabulary
