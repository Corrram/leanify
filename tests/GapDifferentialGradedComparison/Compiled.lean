import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivalence between differential graded objects and complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapDifferentialGradedComparison/article.tex --lean tests/GapDifferentialGradedComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDifferentialGradedComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDifferentialGradedComparison "article.tex" "fnv1a64:dd06b606427cd10b" with GapDifferentialGradedComparison.vocabulary
