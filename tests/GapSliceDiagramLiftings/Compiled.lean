import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting diagrams to slices.
Regenerate the pin with

    lake exe leanify prepare tests/GapSliceDiagramLiftings/article.tex --lean tests/GapSliceDiagramLiftings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSliceDiagramLiftings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSliceDiagramLiftings "article.tex" "fnv1a64:4500eeb48397c13b" with GapSliceDiagramLiftings.vocabulary
