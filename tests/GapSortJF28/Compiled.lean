import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows with fewer uses about sites, sheaves, schemes and elliptic curves (agent JF, checkpoint 2): Separated presheaves and morphisms of sheafifications (2).
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF28/article.tex --lean tests/GapSortJF28/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF28.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF28 "article.tex" "fnv1a64:ec5bac421b13aa2e" with GapSortJF28.vocabulary
