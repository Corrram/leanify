import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 849, batch JB849)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB1877/article.tex --lean tests/GapUnblockJB1877/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB1877.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB1877 "article.tex" "fnv1a64:4f049435af58c093" with GapUnblockJB1877.vocabulary
