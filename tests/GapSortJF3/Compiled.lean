import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about elliptic curves, sites, sheaves and concrete categories (agent JF): Projective coordinates on Weierstrass curves.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF3/article.tex --lean tests/GapSortJF3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF3 "article.tex" "fnv1a64:38eb713b5fa016fc" with GapSortJF3.vocabulary
