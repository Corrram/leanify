import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (round 1, batch JB1)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB2/article.tex --lean tests/GapUnblockJB2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types", "complex"]

#leanify_article GapUnblockJB2 "article.tex" "fnv1a64:c000de132ca7d968" with GapUnblockJB2.vocabulary
