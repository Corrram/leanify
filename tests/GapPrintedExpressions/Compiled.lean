import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Printing fully bracketed expressions.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrintedExpressions/article.tex --lean tests/GapPrintedExpressions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrintedExpressions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrintedExpressions "article.tex" "fnv1a64:ef5bfed84be68dd0" with GapPrintedExpressions.vocabulary
