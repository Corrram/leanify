import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Adjacency in covering graphs and multipartite graphs.
Regenerate the pin with

    lake exe leanify prepare tests/GapMultipartiteAdjacency/article.tex --lean tests/GapMultipartiteAdjacency/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMultipartiteAdjacency.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMultipartiteAdjacency "article.tex" "fnv1a64:c44b7fab08da20e3" with GapMultipartiteAdjacency.vocabulary
