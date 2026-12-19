import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 328, batch JB328)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB831/article.tex --lean tests/GapUnblockJB831/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB831.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB831 "article.tex" "fnv1a64:9cd24c9b59b5b253" with GapUnblockJB831.vocabulary
