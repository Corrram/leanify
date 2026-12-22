import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse comparisons for compositions through an equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapInverseEquivalenceCompositeDuality/article.tex --lean tests/GapInverseEquivalenceCompositeDuality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInverseEquivalenceCompositeDuality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInverseEquivalenceCompositeDuality "article.tex" "fnv1a64:997cb3110b5c61e3" with GapInverseEquivalenceCompositeDuality.vocabulary
