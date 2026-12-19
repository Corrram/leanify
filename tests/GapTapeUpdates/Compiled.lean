import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tape updates and termination.
Regenerate the pin with

    lake exe leanify prepare tests/GapTapeUpdates/article.tex --lean tests/GapTapeUpdates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTapeUpdates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTapeUpdates "article.tex" "fnv1a64:595027627938f278" with GapTapeUpdates.vocabulary
