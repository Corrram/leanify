import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 348, batch JB348)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB870/article.tex --lean tests/GapUnblockJB870/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB870.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB870 "article.tex" "fnv1a64:780c5ec5184f4e9e" with GapUnblockJB870.vocabulary
