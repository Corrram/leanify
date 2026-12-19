import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a shifted arrow after taking opposites.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeShiftedArrowRecovery/article.tex --lean tests/GapOppositeShiftedArrowRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeShiftedArrowRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeShiftedArrowRecovery "article.tex" "fnv1a64:282458f75cbc9271" with GapOppositeShiftedArrowRecovery.vocabulary
