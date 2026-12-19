import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descent to pairs of fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddFractionDescent/article.tex --lean tests/GapAddFractionDescent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddFractionDescent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddFractionDescent "article.tex" "fnv1a64:7e61a6cf93e51fe8" with GapAddFractionDescent.vocabulary
