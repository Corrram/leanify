import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about functors between named categories, sieves, sheaves and schemes (agent JF, checkpoint 4): Sections over open subschemes and restrictions of morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF56/article.tex --lean tests/GapSortJF56/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF56.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF56 "article.tex" "fnv1a64:acd41b2dea67be78" with GapSortJF56.vocabulary
