import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Faithful recovery of an arrow from descent data over a presieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresieveDescentArrowRecoveryValues/article.tex --lean tests/GapPresieveDescentArrowRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresieveDescentArrowRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresieveDescentArrowRecoveryValues "article.tex" "fnv1a64:2407120c18946f00" with GapPresieveDescentArrowRecoveryValues.vocabulary
