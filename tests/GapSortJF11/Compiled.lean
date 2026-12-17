import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about elliptic curves, sites, sheaves and concrete categories (agent JF): Sheaves with values in a category and sheafification (1).
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF11/article.tex --lean tests/GapSortJF11/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF11.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF11 "article.tex" "fnv1a64:fe731629e4709abd" with GapSortJF11.vocabulary
