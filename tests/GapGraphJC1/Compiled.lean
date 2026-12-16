import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, round 1, batch JC1): multigraphs with loops and parallel edges, and their subgraphs.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphJC1/article.tex --lean tests/GapGraphJC1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphJC1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphJC1 "article.tex" "fnv1a64:35ffe3299005c9c1" with GapGraphJC1.vocabulary
