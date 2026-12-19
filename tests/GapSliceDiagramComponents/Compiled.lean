import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component of a slice diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapSliceDiagramComponents/article.tex --lean tests/GapSliceDiagramComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSliceDiagramComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSliceDiagramComponents "article.tex" "fnv1a64:b56eb676795d41dc" with GapSliceDiagramComponents.vocabulary
