import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 386, batch JB386)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB946/article.tex --lean tests/GapUnblockJB946/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB946.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB946 "article.tex" "fnv1a64:e526e2c42bacb74c" with GapUnblockJB946.vocabulary
