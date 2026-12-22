import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 870, batch JB870)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB1918/article.tex --lean tests/GapUnblockJB1918/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB1918.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB1918 "article.tex" "fnv1a64:5b1e378d32424722" with GapUnblockJB1918.vocabulary
