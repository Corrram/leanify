import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 222, batch JB222)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB615/article.tex --lean tests/GapUnblockJB615/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB615.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB615 "article.tex" "fnv1a64:8e99ca1830e6f592" with GapUnblockJB615.vocabulary
