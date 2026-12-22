import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, the tail, batch JC4): walks, trails, paths and cycles in a simple graph, the operations on walks, connected components.
Regenerate the pin with

    lake exe leanify prepare tests/GapWalkJC2/article.tex --lean tests/GapWalkJC2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWalkJC2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWalkJC2 "article.tex" "fnv1a64:b0c39f4c5eb29c30" with GapWalkJC2.vocabulary
