import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about functors between named categories, sieves, sheaves and schemes (agent JF, checkpoint 4): Open subschemes and quasi-coherent ideal sheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF54/article.tex --lean tests/GapSortJF54/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF54.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF54 "article.tex" "fnv1a64:b844a6ed91892dd8" with GapSortJF54.vocabulary
