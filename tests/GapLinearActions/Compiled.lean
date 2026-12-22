import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Linear actions on modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapLinearActions/article.tex --lean tests/GapLinearActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLinearActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLinearActions "article.tex" "fnv1a64:910e5d8f561d9bae" with GapLinearActions.vocabulary
