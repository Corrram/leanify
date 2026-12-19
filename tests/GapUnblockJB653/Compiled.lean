import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 241, batch JB241)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB653/article.tex --lean tests/GapUnblockJB653/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB653.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB653 "article.tex" "fnv1a64:21c241d9e532a1bb" with GapUnblockJB653.vocabulary
