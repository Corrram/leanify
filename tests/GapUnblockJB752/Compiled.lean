import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 290, batch JB290)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB752/article.tex --lean tests/GapUnblockJB752/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB752.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB752 "article.tex" "fnv1a64:5c8b9d8c4c3ce179" with GapUnblockJB752.vocabulary
