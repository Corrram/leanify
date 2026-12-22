import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 29, batch JB29)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB188/article.tex --lean tests/GapUnblockJB188/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB188.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB188 "article.tex" "fnv1a64:dd832e99c7bb05e6" with GapUnblockJB188.vocabulary
