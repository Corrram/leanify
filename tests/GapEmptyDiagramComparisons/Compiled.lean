import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Limits and colimits of empty diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapEmptyDiagramComparisons/article.tex --lean tests/GapEmptyDiagramComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEmptyDiagramComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEmptyDiagramComparisons "article.tex" "fnv1a64:89a3fe9229c4a480" with GapEmptyDiagramComparisons.vocabulary
