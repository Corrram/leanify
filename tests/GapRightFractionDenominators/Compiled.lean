import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Clearing denominators of right fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightFractionDenominators/article.tex --lean tests/GapRightFractionDenominators/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightFractionDenominators.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightFractionDenominators "article.tex" "fnv1a64:1dacdabd9a7f8e5e" with GapRightFractionDenominators.vocabulary
