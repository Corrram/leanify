import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 270, batch JB270)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB711/article.tex --lean tests/GapUnblockJB711/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB711.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB711 "article.tex" "fnv1a64:d2111da8a9b25b47" with GapUnblockJB711.vocabulary
