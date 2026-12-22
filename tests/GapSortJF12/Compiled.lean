import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about elliptic curves, sites, sheaves and concrete categories (agent JF): Sheaves with values in a category and sheafification (2).
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF12/article.tex --lean tests/GapSortJF12/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF12.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF12 "article.tex" "fnv1a64:9798fae5099fe35e" with GapSortJF12.vocabulary
