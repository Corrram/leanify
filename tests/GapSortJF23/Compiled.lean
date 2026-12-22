import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows with fewer uses about sites, sheaves, schemes and elliptic curves (agent JF, checkpoint 2): The finest and the coarsest topologies of a category.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF23/article.tex --lean tests/GapSortJF23/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF23.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF23 "article.tex" "fnv1a64:d6c579322db492cd" with GapSortJF23.vocabulary
