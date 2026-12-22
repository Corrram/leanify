import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 719, batch JB719)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB1614/article.tex --lean tests/GapUnblockJB1614/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB1614.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB1614 "article.tex" "fnv1a64:625a53035c7b5df7" with GapUnblockJB1614.vocabulary
