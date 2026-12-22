import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Vertex sets under pullback and inclusion.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubgraphVertexSets/article.tex --lean tests/GapSubgraphVertexSets/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubgraphVertexSets.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubgraphVertexSets "article.tex" "fnv1a64:87dea478bee11cf4" with GapSubgraphVertexSets.vocabulary
