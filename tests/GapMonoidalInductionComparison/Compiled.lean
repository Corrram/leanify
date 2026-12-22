import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The tensor comparison of an inducing functor is invertible.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidalInductionComparison/article.tex --lean tests/GapMonoidalInductionComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidalInductionComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidalInductionComparison "article.tex" "fnv1a64:23de5de2e951a8b1" with GapMonoidalInductionComparison.vocabulary
