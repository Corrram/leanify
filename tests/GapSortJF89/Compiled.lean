import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about open covers, rational maps, Weierstrass curves, sieves and sheaves (agent JF, checkpoint 5): Flasque sheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF89/article.tex --lean tests/GapSortJF89/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF89.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF89 "article.tex" "fnv1a64:50a31a85c82ff5aa" with GapSortJF89.vocabulary
