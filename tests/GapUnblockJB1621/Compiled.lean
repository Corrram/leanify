import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 722, batch JB722)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB1621/article.tex --lean tests/GapUnblockJB1621/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB1621.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB1621 "article.tex" "fnv1a64:ff27c54f3c748e50" with GapUnblockJB1621.vocabulary
