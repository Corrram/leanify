import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of initial structure by reflection.
Regenerate the pin with

    lake exe leanify prepare tests/GapInitialReflectionRecovery/article.tex --lean tests/GapInitialReflectionRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInitialReflectionRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInitialReflectionRecovery "article.tex" "fnv1a64:6fc2f4ec9097f034" with GapInitialReflectionRecovery.vocabulary
