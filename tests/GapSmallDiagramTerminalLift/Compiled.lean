import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A chosen lift to the terminal vertex equals every selected arrow to that vertex.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmallDiagramTerminalLift/article.tex --lean tests/GapSmallDiagramTerminalLift/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmallDiagramTerminalLift.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmallDiagramTerminalLift "article.tex" "fnv1a64:ba5ed3dcdb97694e" with GapSmallDiagramTerminalLift.vocabulary
