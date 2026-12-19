import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Index and rank in the graph of a tuple.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderedTupleGraphs/article.tex --lean tests/GapOrderedTupleGraphs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderedTupleGraphs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderedTupleGraphs "article.tex" "fnv1a64:9240efb130b6a8d0" with GapOrderedTupleGraphs.vocabulary
