import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descent to quotients and decomposition into fibers.
Regenerate the pin with

    lake exe leanify prepare tests/GapSparseDescent/article.tex --lean tests/GapSparseDescent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSparseDescent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSparseDescent "article.tex" "fnv1a64:dc33e22d1265e2d6" with GapSparseDescent.vocabulary
