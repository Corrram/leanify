import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, the tail, batch JC4): kinds of first-order formulas, consequences of a theory, terms, sentences; Turing machines.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormulaJC1/article.tex --lean tests/GapFormulaJC1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormulaJC1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormulaJC1 "article.tex" "fnv1a64:e9ac145f9801d65c" with GapFormulaJC1.vocabulary
