import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Replacing the diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapChangedDiagramPresentations/article.tex --lean tests/GapChangedDiagramPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChangedDiagramPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChangedDiagramPresentations "article.tex" "fnv1a64:d165d0d8361a2a44" with GapChangedDiagramPresentations.vocabulary
