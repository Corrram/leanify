import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 197, batch JB197)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB565/article.tex --lean tests/GapUnblockJB565/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB565.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB565 "article.tex" "fnv1a64:79df7a2f11a81d34" with GapUnblockJB565.vocabulary
