import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 829, batch JB829)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB1836/article.tex --lean tests/GapUnblockJB1836/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB1836.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB1836 "article.tex" "fnv1a64:d3fe949c529d56a2" with GapUnblockJB1836.vocabulary
