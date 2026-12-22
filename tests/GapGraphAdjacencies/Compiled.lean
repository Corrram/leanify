import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Adjacency in edge presentations and directed graphs.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphAdjacencies/article.tex --lean tests/GapGraphAdjacencies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphAdjacencies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphAdjacencies "article.tex" "fnv1a64:82d8205a1f954f47" with GapGraphAdjacencies.vocabulary
