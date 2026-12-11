import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): graph theory on a type of the article: clique-free and independent-set-free graphs on a set, graphs made of cycles, matching-free graphs and Tutte violators, alternating graphs, partitionable graphs, induced copies, killing copies, copy counts, replacing a vertex, extremal numbers, the Turán density, Turán-maximal and extremal graphs, graphs far from triangle-free, maximum cliques and independent sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphs3/article.tex --lean tests/GapGraphs3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphs3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphs3 "article.tex" "fnv1a64:ecebeda26e985bd8" with GapGraphs3.vocabulary
