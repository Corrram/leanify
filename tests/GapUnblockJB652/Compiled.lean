import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 240, batch JB240)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB652/article.tex --lean tests/GapUnblockJB652/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB652.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB652 "article.tex" "fnv1a64:6b5fe652b5e1fa87" with GapUnblockJB652.vocabulary
