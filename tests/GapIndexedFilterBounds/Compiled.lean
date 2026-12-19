import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products and coproducts of filters.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndexedFilterBounds/article.tex --lean tests/GapIndexedFilterBounds/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndexedFilterBounds.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndexedFilterBounds "article.tex" "fnv1a64:272b750360387e67" with GapIndexedFilterBounds.vocabulary
