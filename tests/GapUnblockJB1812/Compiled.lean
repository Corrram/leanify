import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 817, batch JB817)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB1812/article.tex --lean tests/GapUnblockJB1812/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB1812.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB1812 "article.tex" "fnv1a64:5f771c2eb2285051" with GapUnblockJB1812.vocabulary
