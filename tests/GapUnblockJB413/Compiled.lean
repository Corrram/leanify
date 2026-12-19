import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 121, batch JB121)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB413/article.tex --lean tests/GapUnblockJB413/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB413.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB413 "article.tex" "fnv1a64:92a40bb81e76f54e" with GapUnblockJB413.vocabulary
