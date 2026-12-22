import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Diagrams in slice categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapSliceDiagramLegs/article.tex --lean tests/GapSliceDiagramLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSliceDiagramLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSliceDiagramLegs "article.tex" "fnv1a64:75727d4e4fd19d2a" with GapSliceDiagramLegs.vocabulary
