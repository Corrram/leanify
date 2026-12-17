import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about open covers, rational maps, Weierstrass curves, sieves and sheaves (agent JF, checkpoint 5): Ideals of the coordinate ring of a Weierstrass curve.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF83/article.tex --lean tests/GapSortJF83/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF83.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF83 "article.tex" "fnv1a64:e8a42385f64623e7" with GapSortJF83.vocabulary
