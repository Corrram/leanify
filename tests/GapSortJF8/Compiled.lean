import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about elliptic curves, sites, sheaves and concrete categories (agent JF): Local properties and inverse images of precoverages (1).
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF8/article.tex --lean tests/GapSortJF8/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF8.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF8 "article.tex" "fnv1a64:be717f09fdd151eb" with GapSortJF8.vocabulary
