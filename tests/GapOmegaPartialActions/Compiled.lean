import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Continuous maps with partial values.
Regenerate the pin with

    lake exe leanify prepare tests/GapOmegaPartialActions/article.tex --lean tests/GapOmegaPartialActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOmegaPartialActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOmegaPartialActions "article.tex" "fnv1a64:a09454dded934ec8" with GapOmegaPartialActions.vocabulary
