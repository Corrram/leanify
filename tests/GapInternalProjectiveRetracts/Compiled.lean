import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Retracts of internally projective objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalProjectiveRetracts/article.tex --lean tests/GapInternalProjectiveRetracts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalProjectiveRetracts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalProjectiveRetracts "article.tex" "fnv1a64:85c1343c9f074fe2" with GapInternalProjectiveRetracts.vocabulary
