import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Frame negations.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompleteResidualNegations/article.tex --lean tests/GapCompleteResidualNegations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompleteResidualNegations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompleteResidualNegations "article.tex" "fnv1a64:67c4daed7e2c700a" with GapCompleteResidualNegations.vocabulary
