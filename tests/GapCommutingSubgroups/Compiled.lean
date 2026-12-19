import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products of commuting subgroups.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommutingSubgroups/article.tex --lean tests/GapCommutingSubgroups/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommutingSubgroups.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommutingSubgroups "article.tex" "fnv1a64:d0510b1188da873b" with GapCommutingSubgroups.vocabulary
