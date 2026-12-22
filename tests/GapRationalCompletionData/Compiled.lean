import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Real numbers and the Cauchy completion of the rationals.
Regenerate the pin with

    lake exe leanify prepare tests/GapRationalCompletionData/article.tex --lean tests/GapRationalCompletionData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRationalCompletionData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRationalCompletionData "article.tex" "fnv1a64:03ed3dd9a2519843" with GapRationalCompletionData.vocabulary
