import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a homogeneous arrow from its opposite.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeShiftedDegreeRecovery/article.tex --lean tests/GapOppositeShiftedDegreeRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeShiftedDegreeRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeShiftedDegreeRecovery "article.tex" "fnv1a64:72bcccc0e47e84f4" with GapOppositeShiftedDegreeRecovery.vocabulary
