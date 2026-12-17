import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 8, batch JB8)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB49/article.tex --lean tests/GapUnblockJB49/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB49.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB49 "article.tex" "fnv1a64:a9bc5057395c34a3" with GapUnblockJB49.vocabulary
