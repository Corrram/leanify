import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting order and taking complements of arrangements.
Regenerate the pin with

    lake exe leanify prepare tests/GapEquivariantCombinationSets/article.tex --lean tests/GapEquivariantCombinationSets/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEquivariantCombinationSets.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEquivariantCombinationSets "article.tex" "fnv1a64:e696eb99d0068857" with GapEquivariantCombinationSets.vocabulary
