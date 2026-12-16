import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about elliptic curves, sites, sheaves and concrete categories (agent JF): Monoids and groups as objects of their categories (2).
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF17/article.tex --lean tests/GapSortJF17/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF17.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF17 "article.tex" "fnv1a64:73eb05ac8e950b07" with GapSortJF17.vocabulary
