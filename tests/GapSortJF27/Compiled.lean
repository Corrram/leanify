import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows with fewer uses about sites, sheaves, schemes and elliptic curves (agent JF, checkpoint 2): Separated presheaves and morphisms of sheafifications (1).
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF27/article.tex --lean tests/GapSortJF27/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF27.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF27 "article.tex" "fnv1a64:9b798d1b441294a7" with GapSortJF27.vocabulary
