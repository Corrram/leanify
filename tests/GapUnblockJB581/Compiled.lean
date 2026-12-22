import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 205, batch JB205)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB581/article.tex --lean tests/GapUnblockJB581/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB581.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB581 "article.tex" "fnv1a64:0d5a1108b8adfda9" with GapUnblockJB581.vocabulary
