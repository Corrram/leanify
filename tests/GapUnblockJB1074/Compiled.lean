import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 450, batch JB450)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB1074/article.tex --lean tests/GapUnblockJB1074/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB1074.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB1074 "article.tex" "fnv1a64:ae427e066439cfa6" with GapUnblockJB1074.vocabulary
