import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 332, batch JB332)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB838/article.tex --lean tests/GapUnblockJB838/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB838.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB838 "article.tex" "fnv1a64:6d7452afb5516ea7" with GapUnblockJB838.vocabulary
