import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Quantification and implication of formulas.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormulaArity/article.tex --lean tests/GapFormulaArity/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormulaArity.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormulaArity "article.tex" "fnv1a64:7b8ac5d7d5b33a6f" with GapFormulaArity.vocabulary
