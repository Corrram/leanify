import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about elliptic curves, sites, sheaves and concrete categories (agent JF): Local properties and inverse images of precoverages (2).
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF9/article.tex --lean tests/GapSortJF9/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF9.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF9 "article.tex" "fnv1a64:d2031a10366fc381" with GapSortJF9.vocabulary
