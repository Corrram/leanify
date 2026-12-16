import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (round 1, batch JB2)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB17/article.tex --lean tests/GapUnblockJB17/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB17.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types", "complex"]

#leanify_article GapUnblockJB17 "article.tex" "fnv1a64:5cffef0770e4a226" with GapUnblockJB17.vocabulary
