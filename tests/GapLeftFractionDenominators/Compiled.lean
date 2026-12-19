import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Clearing denominators of left fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftFractionDenominators/article.tex --lean tests/GapLeftFractionDenominators/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftFractionDenominators.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftFractionDenominators "article.tex" "fnv1a64:440c199a7dd7d20a" with GapLeftFractionDenominators.vocabulary
