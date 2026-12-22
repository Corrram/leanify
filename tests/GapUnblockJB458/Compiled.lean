import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 143, batch JB143)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB458/article.tex --lean tests/GapUnblockJB458/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB458.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB458 "article.tex" "fnv1a64:6bc129893e9f97ae" with GapUnblockJB458.vocabulary
