import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 21, batch JB21)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB127/article.tex --lean tests/GapUnblockJB127/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB127.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB127 "article.tex" "fnv1a64:6b19b0cd80ee91ae" with GapUnblockJB127.vocabulary
