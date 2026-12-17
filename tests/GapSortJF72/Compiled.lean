import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about functors between named categories, sieves, sheaves and schemes (agent JF, checkpoint 4): Free functors and their adjunctions (8).
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF72/article.tex --lean tests/GapSortJF72/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF72.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF72 "article.tex" "fnv1a64:548bd998cd1da449" with GapSortJF72.vocabulary
