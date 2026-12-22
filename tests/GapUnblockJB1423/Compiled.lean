import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 623, batch JB623)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB1423/article.tex --lean tests/GapUnblockJB1423/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB1423.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB1423 "article.tex" "fnv1a64:3141f4f19d4bf248" with GapUnblockJB1423.vocabulary
