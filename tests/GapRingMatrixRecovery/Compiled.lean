import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery through the one object matrix category.
Regenerate the pin with

    lake exe leanify prepare tests/GapRingMatrixRecovery/article.tex --lean tests/GapRingMatrixRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRingMatrixRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRingMatrixRecovery "article.tex" "fnv1a64:5b8be8a7ba373d6d" with GapRingMatrixRecovery.vocabulary
