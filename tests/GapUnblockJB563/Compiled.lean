import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 196, batch JB196)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB563/article.tex --lean tests/GapUnblockJB563/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB563.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB563 "article.tex" "fnv1a64:13c4f7cc6feff56f" with GapUnblockJB563.vocabulary
