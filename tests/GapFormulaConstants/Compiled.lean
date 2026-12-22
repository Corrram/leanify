import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naming free variables by constants.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormulaConstants/article.tex --lean tests/GapFormulaConstants/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormulaConstants.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormulaConstants "article.tex" "fnv1a64:000e5d21077806cd" with GapFormulaConstants.vocabulary
