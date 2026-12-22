import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Exactness and additivity.
Regenerate the pin with

    lake exe leanify prepare tests/GapExactFunctors/article.tex --lean tests/GapExactFunctors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExactFunctors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExactFunctors "article.tex" "fnv1a64:c4688799553e2815" with GapExactFunctors.vocabulary
