import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Labelled complete graphs.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphAdjacencyLabels/article.tex --lean tests/GapGraphAdjacencyLabels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphAdjacencyLabels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphAdjacencyLabels "article.tex" "fnv1a64:b63c341f4880d5c7" with GapGraphAdjacencyLabels.vocabulary
