import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 427, batch JB427)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB1029/article.tex --lean tests/GapUnblockJB1029/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB1029.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB1029 "article.tex" "fnv1a64:4ea184bf835f9264" with GapUnblockJB1029.vocabulary
