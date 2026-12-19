import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 221, batch JB221)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB614/article.tex --lean tests/GapUnblockJB614/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB614.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB614 "article.tex" "fnv1a64:a7b2e290537d0c7e" with GapUnblockJB614.vocabulary
