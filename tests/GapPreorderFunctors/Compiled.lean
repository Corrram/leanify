import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functors between preorders.
Regenerate the pin with

    lake exe leanify prepare tests/GapPreorderFunctors/article.tex --lean tests/GapPreorderFunctors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPreorderFunctors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPreorderFunctors "article.tex" "fnv1a64:69318625a90922a3" with GapPreorderFunctors.vocabulary
