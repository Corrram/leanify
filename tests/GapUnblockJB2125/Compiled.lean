import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 973, batch JB973)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB2125/article.tex --lean tests/GapUnblockJB2125/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB2125.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB2125 "article.tex" "fnv1a64:64b3d624dd75d362" with GapUnblockJB2125.vocabulary
