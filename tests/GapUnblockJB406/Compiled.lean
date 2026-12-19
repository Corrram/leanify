import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 118, batch JB118)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB406/article.tex --lean tests/GapUnblockJB406/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB406.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB406 "article.tex" "fnv1a64:73a7c5accea11fb2" with GapUnblockJB406.vocabulary
