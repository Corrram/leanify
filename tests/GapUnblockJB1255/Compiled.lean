import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 540, batch JB540)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB1255/article.tex --lean tests/GapUnblockJB1255/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB1255.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB1255 "article.tex" "fnv1a64:713f95d1f4b6fe59" with GapUnblockJB1255.vocabulary
