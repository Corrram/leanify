import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 883, batch JB883)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB1945/article.tex --lean tests/GapUnblockJB1945/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB1945.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB1945 "article.tex" "fnv1a64:63d8cc7ea55ba51d" with GapUnblockJB1945.vocabulary
