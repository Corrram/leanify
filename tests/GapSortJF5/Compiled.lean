import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about elliptic curves, sites, sheaves and concrete categories (agent JF): Division polynomials and reduction of elliptic curves.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF5/article.tex --lean tests/GapSortJF5/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF5.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF5 "article.tex" "fnv1a64:4de62054451b4f2e" with GapSortJF5.vocabulary
