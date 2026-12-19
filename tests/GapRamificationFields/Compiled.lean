import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing decomposition and inertia fields.
Regenerate the pin with

    lake exe leanify prepare tests/GapRamificationFields/article.tex --lean tests/GapRamificationFields/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRamificationFields.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRamificationFields "article.tex" "fnv1a64:017d69c6e7ba9f6a" with GapRamificationFields.vocabulary
