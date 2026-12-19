import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Structured arrow diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapArrowDiagramComparisons/article.tex --lean tests/GapArrowDiagramComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArrowDiagramComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArrowDiagramComparisons "article.tex" "fnv1a64:ead2d72c360fcbd0" with GapArrowDiagramComparisons.vocabulary
