import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 39, batch JB39)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB227/article.tex --lean tests/GapUnblockJB227/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB227.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB227 "article.tex" "fnv1a64:ed357c49ffbacebf" with GapUnblockJB227.vocabulary
