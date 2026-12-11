import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): simple graphs on a type that the article binds (`SimpleGraph V`): adjacency, cliques, independent sets, covers, connectedness, the complete and the star graph.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphs/article.tex --lean tests/GapGraphs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphs "article.tex" "fnv1a64:f2915de3091b8dcc" with GapGraphs.vocabulary
