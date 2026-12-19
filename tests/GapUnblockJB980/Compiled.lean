import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 403, batch JB403)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB980/article.tex --lean tests/GapUnblockJB980/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB980.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB980 "article.tex" "fnv1a64:dd5c381f7f06a272" with GapUnblockJB980.vocabulary
