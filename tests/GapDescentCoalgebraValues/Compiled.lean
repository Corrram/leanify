import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The value of a descent coalgebra at a chosen index.
Regenerate the pin with

    lake exe leanify prepare tests/GapDescentCoalgebraValues/article.tex --lean tests/GapDescentCoalgebraValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDescentCoalgebraValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDescentCoalgebraValues "article.tex" "fnv1a64:010ac46b06632a95" with GapDescentCoalgebraValues.vocabulary
