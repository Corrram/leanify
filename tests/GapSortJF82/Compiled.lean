import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about open covers, rational maps, Weierstrass curves, sieves and sheaves (agent JF, checkpoint 5): Regular functions on Weierstrass curves.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF82/article.tex --lean tests/GapSortJF82/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF82.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF82 "article.tex" "fnv1a64:765a302f270232f1" with GapSortJF82.vocabulary
