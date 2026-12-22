import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Negation and equivalence in an interpretation.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormulaValuations/article.tex --lean tests/GapFormulaValuations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormulaValuations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormulaValuations "article.tex" "fnv1a64:74701b1ce2f5753c" with GapFormulaValuations.vocabulary
