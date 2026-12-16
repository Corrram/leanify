import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about elliptic curves, sites, sheaves and concrete categories (agent JF): Weierstrass curves: invariants and normal forms.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF1/article.tex --lean tests/GapSortJF1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF1 "article.tex" "fnv1a64:65ad93285f72d2e3" with GapSortJF1.vocabulary
