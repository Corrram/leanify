import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Skew adjoint parts and unitary conjugation.
Regenerate the pin with

    lake exe leanify prepare tests/GapRealStarOperations/article.tex --lean tests/GapRealStarOperations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRealStarOperations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRealStarOperations "article.tex" "fnv1a64:82f33cbd3c510b50" with GapRealStarOperations.vocabulary
