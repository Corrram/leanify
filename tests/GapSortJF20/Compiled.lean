import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows with fewer uses about sites, sheaves, schemes and elliptic curves (agent JF, checkpoint 2): The topologies on the category of schemes.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF20/article.tex --lean tests/GapSortJF20/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF20.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF20 "article.tex" "fnv1a64:4e9d37a684d6e21d" with GapSortJF20.vocabulary
