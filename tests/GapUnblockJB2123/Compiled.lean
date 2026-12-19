import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 972, batch JB972)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB2123/article.tex --lean tests/GapUnblockJB2123/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB2123.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB2123 "article.tex" "fnv1a64:9cc4b789f6a19ff0" with GapUnblockJB2123.vocabulary
