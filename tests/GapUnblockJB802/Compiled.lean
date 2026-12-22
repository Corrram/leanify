import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 314, batch JB314)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB802/article.tex --lean tests/GapUnblockJB802/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB802.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB802 "article.tex" "fnv1a64:54b6bfa9ccea9b62" with GapUnblockJB802.vocabulary
