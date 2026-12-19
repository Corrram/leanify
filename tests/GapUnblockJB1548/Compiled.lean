import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 686, batch JB686)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB1548/article.tex --lean tests/GapUnblockJB1548/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB1548.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB1548 "article.tex" "fnv1a64:ab48f628426bca65" with GapUnblockJB1548.vocabulary
