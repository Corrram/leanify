import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 34, batch JB34)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB215/article.tex --lean tests/GapUnblockJB215/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB215.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB215 "article.tex" "fnv1a64:e84e4c0169ca3603" with GapUnblockJB215.vocabulary
