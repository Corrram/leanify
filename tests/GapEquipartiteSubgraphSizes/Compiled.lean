import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sizes of complete equipartite subgraphs.
Regenerate the pin with

    lake exe leanify prepare tests/GapEquipartiteSubgraphSizes/article.tex --lean tests/GapEquipartiteSubgraphSizes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEquipartiteSubgraphSizes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEquipartiteSubgraphSizes "article.tex" "fnv1a64:645e82faaa8ec0b1" with GapEquipartiteSubgraphSizes.vocabulary
