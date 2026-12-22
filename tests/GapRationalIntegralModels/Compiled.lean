import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Integral closure of the integers in the rationals.
Regenerate the pin with

    lake exe leanify prepare tests/GapRationalIntegralModels/article.tex --lean tests/GapRationalIntegralModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRationalIntegralModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRationalIntegralModels "article.tex" "fnv1a64:712afdc6e4760207" with GapRationalIntegralModels.vocabulary
