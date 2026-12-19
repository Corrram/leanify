import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component of a coslice diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapCosliceDiagramComponents/article.tex --lean tests/GapCosliceDiagramComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCosliceDiagramComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCosliceDiagramComponents "article.tex" "fnv1a64:2eaa95d89bd883dc" with GapCosliceDiagramComponents.vocabulary
