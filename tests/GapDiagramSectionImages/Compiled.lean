import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting sections of diagrams of sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiagramSectionImages/article.tex --lean tests/GapDiagramSectionImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiagramSectionImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiagramSectionImages "article.tex" "fnv1a64:84ed50444e71ee96" with GapDiagramSectionImages.vocabulary
