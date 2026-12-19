import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Preservation of extremal objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapEmptyDiagramPreservation/article.tex --lean tests/GapEmptyDiagramPreservation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEmptyDiagramPreservation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEmptyDiagramPreservation "article.tex" "fnv1a64:a963dc15e4ce9ee6" with GapEmptyDiagramPreservation.vocabulary
