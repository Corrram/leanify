import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Stack transitions.
Regenerate the pin with

    lake exe leanify prepare tests/GapMachineTransitionData/article.tex --lean tests/GapMachineTransitionData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMachineTransitionData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMachineTransitionData "article.tex" "fnv1a64:737935d42a79b9ed" with GapMachineTransitionData.vocabulary
