import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 617, batch JB617)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB1411/article.tex --lean tests/GapUnblockJB1411/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB1411.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB1411 "article.tex" "fnv1a64:c62a747342471af5" with GapUnblockJB1411.vocabulary
