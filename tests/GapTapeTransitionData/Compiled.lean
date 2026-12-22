import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tape transitions.
Regenerate the pin with

    lake exe leanify prepare tests/GapTapeTransitionData/article.tex --lean tests/GapTapeTransitionData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTapeTransitionData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTapeTransitionData "article.tex" "fnv1a64:6354ef4e7c87def3" with GapTapeTransitionData.vocabulary
