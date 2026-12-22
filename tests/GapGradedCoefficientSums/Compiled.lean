import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Graded coefficient sums.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedCoefficientSums/article.tex --lean tests/GapGradedCoefficientSums/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedCoefficientSums.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedCoefficientSums "article.tex" "fnv1a64:e2a8c2961df2346e" with GapGradedCoefficientSums.vocabulary
