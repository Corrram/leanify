import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing representatives of filtered colimits.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilteredDiagramElements/article.tex --lean tests/GapFilteredDiagramElements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilteredDiagramElements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilteredDiagramElements "article.tex" "fnv1a64:2ed823fe9679efcb" with GapFilteredDiagramElements.vocabulary
