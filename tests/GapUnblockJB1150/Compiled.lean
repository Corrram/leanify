import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 488, batch JB488)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB1150/article.tex --lean tests/GapUnblockJB1150/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB1150.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB1150 "article.tex" "fnv1a64:7c8ee796a0079b55" with GapUnblockJB1150.vocabulary
