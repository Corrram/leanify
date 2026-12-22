import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 117, batch JB117)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB404/article.tex --lean tests/GapUnblockJB404/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB404.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB404 "article.tex" "fnv1a64:a9983247bd6e8e6c" with GapUnblockJB404.vocabulary
