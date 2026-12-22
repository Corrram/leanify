import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Variable assignments under quantification.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormulaAssignments/article.tex --lean tests/GapFormulaAssignments/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormulaAssignments.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormulaAssignments "article.tex" "fnv1a64:ffb1607e07f679e2" with GapFormulaAssignments.vocabulary
