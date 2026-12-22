import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projections onto adjoint summands.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjointDirectSumComponents/article.tex --lean tests/GapAdjointDirectSumComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjointDirectSumComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjointDirectSumComponents "article.tex" "fnv1a64:8507d684c7c09e4d" with GapAdjointDirectSumComponents.vocabulary
