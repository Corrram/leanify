import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Adjoining arrows to a chosen vertex of a bounded diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapBoundedDiagramConeExtensions/article.tex --lean tests/GapBoundedDiagramConeExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBoundedDiagramConeExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBoundedDiagramConeExtensions "article.tex" "fnv1a64:d8bf1b009f063050" with GapBoundedDiagramConeExtensions.vocabulary
