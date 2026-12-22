import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 44, batch JB44)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB237/article.tex --lean tests/GapUnblockJB237/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB237.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB237 "article.tex" "fnv1a64:6e758bb3048ebbd3" with GapUnblockJB237.vocabulary
