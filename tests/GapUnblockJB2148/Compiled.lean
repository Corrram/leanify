import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 985, batch JB985)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB2148/article.tex --lean tests/GapUnblockJB2148/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB2148.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB2148 "article.tex" "fnv1a64:413169fa291eb19d" with GapUnblockJB2148.vocabulary
