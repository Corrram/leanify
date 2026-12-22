import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 131, batch JB131)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB433/article.tex --lean tests/GapUnblockJB433/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB433.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB433 "article.tex" "fnv1a64:0b1a639ae686a91a" with GapUnblockJB433.vocabulary
