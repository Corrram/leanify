import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows with fewer uses about sites, sheaves, schemes and elliptic curves (agent JF, checkpoint 2): Polynomials, normal forms and models of Weierstrass curves (2).
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF30/article.tex --lean tests/GapSortJF30/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF30.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF30 "article.tex" "fnv1a64:96b439b909c08c5f" with GapSortJF30.vocabulary
