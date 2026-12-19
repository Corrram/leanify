import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 1007, batch JB1007)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB2192/article.tex --lean tests/GapUnblockJB2192/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB2192.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB2192 "article.tex" "fnv1a64:a1156e8d41c91f9a" with GapUnblockJB2192.vocabulary
