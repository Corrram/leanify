import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 421, batch JB421)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB1017/article.tex --lean tests/GapUnblockJB1017/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB1017.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB1017 "article.tex" "fnv1a64:a3e3113e3773e7a7" with GapUnblockJB1017.vocabulary
