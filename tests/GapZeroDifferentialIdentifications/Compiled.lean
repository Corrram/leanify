import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cycles and homology at a vanishing differential.
Regenerate the pin with

    lake exe leanify prepare tests/GapZeroDifferentialIdentifications/article.tex --lean tests/GapZeroDifferentialIdentifications/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapZeroDifferentialIdentifications.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapZeroDifferentialIdentifications "article.tex" "fnv1a64:7b92191cf45b0c07" with GapZeroDifferentialIdentifications.vocabulary
