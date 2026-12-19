import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 345, batch JB345)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB864/article.tex --lean tests/GapUnblockJB864/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB864.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB864 "article.tex" "fnv1a64:dd9df7c2e91ce03c" with GapUnblockJB864.vocabulary
