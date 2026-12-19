import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The diagonal action on one copy is the regular action.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiagonalActionSingleValues/article.tex --lean tests/GapDiagonalActionSingleValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiagonalActionSingleValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiagonalActionSingleValues "article.tex" "fnv1a64:baec5bccbc15060c" with GapDiagonalActionSingleValues.vocabulary
