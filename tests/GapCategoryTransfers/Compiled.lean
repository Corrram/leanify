import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Canonical maps and restrictions.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoryTransfers/article.tex --lean tests/GapCategoryTransfers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoryTransfers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoryTransfers "article.tex" "fnv1a64:92ac45f33b5d1b34" with GapCategoryTransfers.vocabulary
