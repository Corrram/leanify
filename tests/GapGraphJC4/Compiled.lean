import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, round 1, batch JC1): multigraphs with loops and parallel edges, and their subgraphs.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphJC4/article.tex --lean tests/GapGraphJC4/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphJC4.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphJC4 "article.tex" "fnv1a64:c91841d91ae8d7b4" with GapGraphJC4.vocabulary
