import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about functors between named categories, sieves, sheaves and schemes (agent JF, checkpoint 4): Sieves, functors and topologies (2).
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF53/article.tex --lean tests/GapSortJF53/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF53.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF53 "article.tex" "fnv1a64:2bf1c196b1e5a0e6" with GapSortJF53.vocabulary
