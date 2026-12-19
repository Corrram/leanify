import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that entries of the ledger need (checkpoint 978, batch JB978)
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJB2134/article.tex --lean tests/GapUnblockJB2134/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJB2134.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJB2134 "article.tex" "fnv1a64:4ac752179d274ef9" with GapUnblockJB2134.vocabulary
