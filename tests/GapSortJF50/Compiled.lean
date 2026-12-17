import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about functors between named categories, sieves, sheaves and schemes (agent JF, checkpoint 4): Change of rings and local cohomology as functors (2).
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF50/article.tex --lean tests/GapSortJF50/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF50.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF50 "article.tex" "fnv1a64:fd07a72f670ac8b0" with GapSortJF50.vocabulary
