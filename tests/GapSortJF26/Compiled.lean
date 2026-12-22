import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows with fewer uses about sites, sheaves, schemes and elliptic curves (agent JF, checkpoint 2): Isomorphisms, slices and pullbacks of precoverages (2).
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF26/article.tex --lean tests/GapSortJF26/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF26.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF26 "article.tex" "fnv1a64:3ff5f46b0940e75c" with GapSortJF26.vocabulary
