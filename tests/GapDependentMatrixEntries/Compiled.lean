import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows and columns with varying entry types.
Regenerate the pin with

    lake exe leanify prepare tests/GapDependentMatrixEntries/article.tex --lean tests/GapDependentMatrixEntries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDependentMatrixEntries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDependentMatrixEntries "article.tex" "fnv1a64:66648151c6dd223d" with GapDependentMatrixEntries.vocabulary
