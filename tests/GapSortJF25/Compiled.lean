import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows with fewer uses about sites, sheaves, schemes and elliptic curves (agent JF, checkpoint 2): Isomorphisms, slices and pullbacks of precoverages (1).
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF25/article.tex --lean tests/GapSortJF25/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF25.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF25 "article.tex" "fnv1a64:a9dd308347459358" with GapSortJF25.vocabulary
