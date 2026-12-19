import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Edges in graph products and complete bipartite graphs.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphProductEdges/article.tex --lean tests/GapGraphProductEdges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphProductEdges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphProductEdges "article.tex" "fnv1a64:6281b23f503e3886" with GapGraphProductEdges.vocabulary
