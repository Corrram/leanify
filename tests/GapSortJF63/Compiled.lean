import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about functors between named categories, sieves, sheaves and schemes (agent JF, checkpoint 4): Kernels, images and biproducts of modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF63/article.tex --lean tests/GapSortJF63/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF63.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF63 "article.tex" "fnv1a64:049ca2cea30bf0ac" with GapSortJF63.vocabulary
